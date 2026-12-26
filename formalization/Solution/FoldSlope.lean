module

public import Solution.Fold
public import Solution.RestPoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The derivatives at zero in (1.5). Differentiate the stationary equation
on the right. In the identity for the slope, the factor D in front of
the correction makes its zero-noise trace sufficient.
-/

@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Tilt
open EvenDescent

def height (K D : ℝ) := graph K D (fold K D)
def offset (K b D : ℝ) := b * height K D - fold K D

theorem height_zero {K : ℝ} (hK : 128 ≤ K) : height K 0 = -2 / 3 := by
  rw [height, fold_zero hK, graph_zero]
  norm_num [f]

theorem offset_zero {K : ℝ} (hK : 128 ≤ K) (b : ℝ) : offset K b 0 = a₀ b := by
  rw [offset, height_zero hK, fold_zero hK, a₀]
  ring

theorem fold_critical {K : ℝ} (hK : 128 ≤ K) :
    ∀ᶠ D in 𝓝 (0 : ℝ), slope K (√D,fold K D) = 0 := by
  have h : Tendsto sqrt (𝓝 (0 : ℝ)) (𝓝 0) := by simpa using continuous_sqrt.tendsto 0
  filter_upwards [h.eventually (fold_root hK)] with D hd
  exact (hd.2 _ (Ioo_subset_Icc_self hd.1)).mpr rfl

theorem correction_x_zero {K : ℝ} (hK : 128 ≤ K) :
    right (correction K) (0,-1) = (2 - K) / K ^ 2 := by
  have ht := right_deriv (correction_smooth hK) 0 (-1)
  simp_rw [correction_zero hK] at ht
  have hu := hasDerivAt_id' (-1 : ℝ)
  have hd := hu.neg.div ((hu.pow 2).const_add (K-1)) (by norm_num; linarith)
  have he := ht.unique hd
  rw [he]
  norm_num
  ring

theorem fold_smoothAt {K : ℝ} (hK : 128 ≤ K) :
    ContDiffWithinAt ℝ ∞ (fold K) (Ici 0) 0 := by
  obtain ⟨a, ha, hs⟩ := fold_smooth hK
  exact (hs 0 ⟨le_rfl, ha.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ha)

theorem fold_comp {K : ℝ} (hK : 128 ≤ K) {F : Pair → ℝ}
    (hF : ContDiff ℝ ∞ F) (he : EvenFirst F) :
    DifferentiableWithinAt ℝ (fun D => F (√D,fold K D)) (Ici 0) 0 := by
  have hd := (lift_smooth hF he).differentiableOn (by simp)
  exact DifferentiableWithinAt.comp (g := lift F) (f := fun D => (D,fold K D)) 0 (hd (0,fold K 0) ⟨le_rfl, mem_univ _⟩)
    (differentiableWithinAt_id.prodMk ((fold_smoothAt hK).differentiableWithinAt (by simp)))
    (fun _ hd => ⟨hd,mem_univ _⟩)

theorem D_mul_deriv {g : ℝ → ℝ} (hg : DifferentiableWithinAt ℝ g (Ici 0) 0) :
    HasDerivWithinAt (fun D => D * g D) (g 0) (Ici 0) 0 := by
  simpa using! ((hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.mul hg.hasDerivWithinAt)

theorem fold_deriv {K : ℝ} (hK : 128 ≤ K) :
    HasDerivWithinAt (fold K) (1 / (2 * K) - 1 / K ^ 2) (Ici 0) 0 := by
  have hf := ((fold_smoothAt hK).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hu := D_mul_deriv (fold_comp hK (right_smooth (correction_smooth hK))
    (right_even (correction_smooth hK) (correction_even hK)))
  have hd := ((hf.pow 2).const_sub 1).add hu
  have he : ∀ᶠ D in 𝓝[Ici (0 : ℝ)] 0,
      0 = (1 - fold K D ^ 2) + D * right (correction K) (√D,fold K D) := by
    filter_upwards [(fold_critical hK).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with D hD hm
    rw [slope_eq hK, sq_sqrt hm] at hD
    exact hD.symm
  have hz := hd.congr_of_eventuallyEq (f₁ := fun _ => 0) he
    (by simp [fold_zero hK])
  have e := hz.derivWithin (uniqueDiffOn_Ici (0 : ℝ) 0 le_rfl)
  rw [(hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici (0 : ℝ) 0 le_rfl)] at e
  simp only [fold_zero hK, sqrt_zero, correction_x_zero hK, Nat.cast_ofNat,
    show (2:ℕ)-1=1 from rfl, pow_one] at e
  convert hf using 1
  have hk : 0 < K := by linarith
  field_simp at e ⊢
  linarith

theorem height_deriv {K : ℝ} (hK : 128 ≤ K) :
    HasDerivWithinAt (height K) (1 / K) (Ici 0) 0 := by
  have hg := D_mul_deriv (fold_comp hK (correction_smooth hK) (correction_even hK))
  have hf := (f_deriv (fold K 0)).comp_hasDerivWithinAt 0 (fold_deriv hK)
  have hd := hf.add hg
  have ht := hd.congr_of_mem (f₁ := height K) (fun D hD => graph_eq hK hD _) le_rfl
  convert ht using 1
  simp only [fold_zero hK, sqrt_zero, correction_zero hK]
  ring

theorem offset_deriv {K : ℝ} (hK : 128 ≤ K) (b : ℝ) :
    HasDerivWithinAt (offset K b) (β K b) (Ici 0) 0 := by
  convert! ((height_deriv hK).const_mul b).sub (fold_deriv hK) using 1
  unfold β
  ring

theorem offset_smooth {K : ℝ} (hK : 128 ≤ K) (b : ℝ) {t : ℝ}
    (h : ContDiffOn ℝ ∞ (fold K) (Icc 0 t)) :
    ContDiffOn ℝ ∞ (offset K b) (Icc 0 t) := by
  have hc : ContDiffOn ℝ ∞ (height K) (Icc 0 t) :=
    (graph_smooth hK).comp (contDiffOn_id.prodMk h)
      (fun _ hd => ⟨hd.1, mem_univ _⟩)
  exact (contDiffOn_const.mul hc).sub h

theorem offset_increasing {K b : ℝ} (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b) :
    ∃ t : ℝ, 0 < t ∧ ContDiffOn ℝ ∞ (fold K) (Icc 0 t) ∧ StrictMonoOn (offset K b) (Icc 0 t) := by
  obtain ⟨s, hs, hfold⟩ := fold_smooth hK
  have hoff := offset_smooth hK b hfold
  have hc := hoff.continuousOn_derivWithin (uniqueDiffOn_Icc hs) (by simp)
  have h0 : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs.le⟩
  have hh := ((offset_deriv hK b).mono (show Icc 0 s ⊆ Ici (0 : ℝ) from Icc_subset_Ici_self)).derivWithin
    (uniqueDiffOn_Icc hs 0 h0)
  have hp : 0 < derivWithin (offset K b) (Icc 0 s) 0 := hh.symm ▸ beta_pos hK hb
  have he : ∀ᶠ D in 𝓝[≥] (0 : ℝ), D ∈ Icc 0 s ∧
      0 < derivWithin (offset K b) (Icc 0 s) D := by
    have h := (hc 0 h0).eventually (lt_mem_nhds hp)
    rw [show 𝓝[Icc 0 s] (0 : ℝ) = 𝓝[≥] 0 from nhdsWithin_Icc_eq_nhdsGE hs] at h
    exact Eventually.and (Icc_mem_nhdsGE hs) h
  obtain ⟨t, ht, hf⟩ := closed_neighborhood he
  have hsub : Icc 0 t ⊆ Icc 0 s := fun D hD => (hf D hD).1
  refine ⟨t, ht, hfold.mono hsub, strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hoff.continuousOn.mono hsub) ?_⟩
  intro D hD
  have hm : Icc 0 s ∈ 𝓝 D := mem_of_superset (mem_interior_iff_mem_nhds.mp hD) hsub
  rw [← derivWithin_of_mem_nhds hm]
  exact (hf D (interior_subset hD)).2

end KineticCanards.Tilt
