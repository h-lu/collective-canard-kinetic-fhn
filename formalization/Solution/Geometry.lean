module

public import Solution.Landing
import Mathlib.Tactic.Linarith

/-!
The full stationary geometry on a closed diffusivity window, with a
single upper endpoint for all offsets and radii. The inverse is defined
on the image of the entire monotone interval. Its value at a₀ is zero.
-/

@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Tilt

open scoped Classical in
def inverse (K b d a : ℝ) :=
  if h : ∃ D ∈ Icc (0 : ℝ) d, offset K b D = a then h.choose else 0

def geometry (K b d : ℝ) : Geometry :=
  ⟨d, graph K, fold K, inverse K b d, landing K⟩

theorem inverse_spec {K b d a : ℝ} (hK : 128 ≤ K) (hd : 0 < d)
    (hc : ContinuousOn (offset K b) (Icc 0 d)) (hm : StrictMonoOn (offset K b) (Icc 0 d))
    (ha : a ∈ Icc (a₀ b) (offset K b d)) :
    inverse K b d a ∈ Icc 0 d ∧
    ∀ D ∈ Icc 0 d, offset K b D = a ↔ D = inverse K b d a := by
  have ex : ∃ D ∈ Icc 0 d, offset K b D = a :=
    intermediate_value_Icc hd.le hc (by rwa [offset_zero hK])
  have hi : inverse K b d a ∈ Icc 0 d ∧ offset K b (inverse K b d a) = a := by
    rw [inverse, dite_eq_left ex]
    exact ex.choose_spec
  refine ⟨hi.1, fun D hD => ⟨fun e => hm.injOn hD hi.1 (e.trans hi.2.symm), ?_⟩⟩
  rintro rfl
  exact hi.2

/-- The regularity and strict signs retained for constructing the branch
and for slow passage. These data are proved simultaneously with validity. -/
structure Window (K b d Rm : ℝ) : Prop where
  domain : d ∈ Ioo 0 K
  smooth : ContDiffOn ℝ ∞ (fold K) (Icc 0 d)
  monotone : StrictMonoOn (offset K b) (Icc 0 d)
  minimum : ∀ D ∈ Icc 0 d, (geometry K b d).minimum D
  shape : ∀ D ∈ Icc 0 d, Shape K D Rm

theorem window_exists {K b Rm : ℝ} (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b)
    (hRm : 1 < Rm ∧ Rm < 2) :
    ∃ d : ℝ, Window K b d Rm := by
  obtain ⟨s, hs, hf, hm⟩ := offset_increasing hK hb
  have hk : 0 < K := by linarith
  have h₁ := (minimum_region hK).and (shape_region hK hRm)
  have h₂ := ((h₁.and (gt_mem_nhds hk)).filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ D in 𝓝[≥] (0 : ℝ), D ∈ Icc 0 s from Icc_mem_nhdsGE hs)
  obtain ⟨d, hd, h⟩ := closed_neighborhood h₂
  have hsub : Icc 0 d ⊆ Icc 0 s := fun D hD => (h D hD).2
  exact ⟨d, ⟨hd, (h d (right_mem_Icc.mpr hd.le)).1.2⟩, hf.mono hsub, hm.mono hsub,
    fun D hD => (h D hD).1.1.1, fun D hD => (h D hD).1.1.2⟩

namespace Window
variable {K b d Rm η : ℝ}

theorem restrict (hw : Window K b d Rm) {e : ℝ} (he : e ∈ Ioc 0 d) :
    Window K b e Rm :=
  let sub : Icc (0 : ℝ) e ⊆ Icc 0 d := Icc_subset_Icc_right he.2
  ⟨⟨he.1,he.2.trans_lt hw.domain.2⟩, hw.smooth.mono sub, hw.monotone.mono sub,
   fun D hD => hw.minimum D (sub hD), fun D hD => hw.shape D (sub hD)⟩

theorem room (hw : Window K b d Rm) (hK : 128 ≤ K) : a₀ b < offset K b d := by
  rw [← offset_zero hK b]
  have hd := hw.domain.1
  exact hw.monotone (left_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le) hd

theorem valid (hw : Window K b d Rm) (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b)
    (hη : a₀ b + η ≤ offset K b d) :
    (geometry K b d).valid K b Rm η := by
  have hi := fun a ha => inverse_spec (a := a) hK hw.domain.1
    (offset_smooth hK b hw.smooth).continuousOn hw.monotone ha
  refine ⟨hw.domain, fold_zero hK, ?_, fun v _ => graph_zero K v,
    fun D hD v _ w => consistency hK hD.1 v w, ?_, hw.smooth, ?_, offset_deriv hK b,
    beta_pos hK hb, fun a ha => hi a ⟨ha.1, ha.2.trans hη⟩⟩
  · have h := hi (a₀ b) ⟨le_rfl, (hw.room hK).le⟩
    exact ((h.2 0 (left_mem_Icc.mpr hw.domain.1.le)).mp (offset_zero hK b)).symm
  · exact (graph_smooth hK).mono (prod_mono Icc_subset_Ici_self (subset_univ _))
  · intro D hD
    refine ⟨hw.minimum D hD, fun R hR => ?_⟩
    obtain ⟨hl, he⟩ := (hw.shape D hD).landing_spec hK hR
    refine ⟨hl, fun l h => ?_⟩
    simpa only [geometry, rise, sub_eq_add_neg, add_left_inj] using he l h

theorem choose_eta (hw : Window K b d Rm) (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b) :
    ∃ η ∈ Ioc (0 : ℝ) (1/8), a₀ b + η < offset K b d ∧
      (geometry K b d).valid K b Rm η := by
  let η := min (1 / 8) ((offset K b d - a₀ b) / 2)
  have he : 0 < η := lt_min (by norm_num) (half_pos (sub_pos.mpr (hw.room hK)))
  have hg : a₀ b + η < offset K b d := by
    have ht : η ≤ (offset K b d - a₀ b) / 2 := min_le_right _ _
    linarith [hw.room hK]
  exact ⟨η, ⟨he,min_le_left _ _⟩, hg, hw.valid hK hb hg.le⟩

end Window
end KineticCanards.Tilt

namespace KineticCanards

/-- The stationary part of Theorem 1.1, including the entire inverse
interval and the two-sided mean-consistency characterization. -/
theorem geometry_exists (K b Rm : ℝ)
    (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b ∧ b < 1 / 2) (hRm : 1 < Rm ∧ Rm < 2) :
    ∃ η ∈ Ioc (0 : ℝ) (1/8), ∃ g : Geometry, g.valid K b Rm η := by
  obtain ⟨d, hw⟩ := Tilt.window_exists hK hb.1 hRm
  obtain ⟨η, he, _, hv⟩ := hw.choose_eta hK hb.1
  exact ⟨η, he, _, hv⟩

end KineticCanards
