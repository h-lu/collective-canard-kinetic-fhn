module
public import Solution.BranchAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity after rescaling the period, regularity of the kinetic
solution, and forward instability on the selected branch. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Branch
variable {K b Rm a ε D E R S c C d M η : ℝ}

variable {B : Model} {L : ℝ}
namespace Slice
variable (H : Slice K b a ε d Rm c C M L B)
include H

theorem diff_cont : ContinuousOn (B.diff K b a ε d) (band M Rm ε) := by
  have hc := H.high
  have hh : 0 < hi K b (right C) := hi_pos H.beta (right_pos hc)
  have he := H.small.1
  have hd := H.window.domain.1
  have hL : 0 ≤ 4*hi K b (right C)*ε*d := by positivity
  let F := B.diff K b a ε d
  have h (x) (hx : x ∈ band M Rm ε) (y) (hy : y ∈ band M Rm ε) (hxy : x < y) :
      dist (F x) (F y) ≤ (4*hi K b (right C)*ε*d)*dist x y := by
    rw [Real.dist_eq,dist_comm x y,Real.dist_eq,abs_of_pos (sub_pos.mpr hxy)]
    have hm := H.width hx hy hxy
    apply (hm.dist H.beta (right_pos hc) he (H.in_diff hx).1 hxy
      (hy.2.trans_lt H.rightEnd.2)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (H.in_diff hx).2 (by positivity)) (sub_nonneg.mpr hxy.le)
  apply LipschitzOnWith.continuousOn (K := (⟨_,hL⟩ : NNReal))
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · exact h _ hx _ hy hxy
  · simp [hxy]
  · rw [dist_comm,dist_comm x]; exact h _ hy _ hx hxy

theorem continuous : branchContinuous (B.select K b a ε d) (band M Rm ε) := by
  have he : (fun R => (B.select K b a ε d R).D) =ᶠ[𝓟 (band M Rm ε)] B.diff K b a ε d :=
    fun _ hr => (H.shape hr).fixed
  refine branchContinuous_of_joint isCompact_Icc ?_ (H.diff_cont.congr he) ?_
  · exact H.excursions.period.comp (H.diff_cont.prodMk continuousOn_id)
      (fun r hr => ⟨H.in_slab hr,H.in_broad hr⟩)
  · have h := H.diff_cont.comp (s := band M Rm ε ×ˢ Icc (0:ℝ) 1)
      continuous_fst.continuousOn (fun _ h => h.1)
    exact H.excursions.path.comp (h.prodMk continuousOn_id)
      (fun z hz => ⟨H.in_slab hz.1,H.in_broad hz.1,hz.2⟩)

theorem posed (hr : R ∈ band M Rm ε) :
    wellPosed K b a ε (B.diff K b a ε d R) :=
  kinetic_well_posed H.coupling H.recovery.le a (Ioc_subset_Icc_self H.small) (H.in_diff hr).1.le

theorem periodic (hr : R ∈ band M Rm ε) :
    (B.select K b a ε d R).periodic (Tilt.geometry K b d) K b a ε R := by
  have h := H.shape hr
  have hf := h.solves
  rw [H.fit_cell hr] at hf
  have hb : b ∈ Ioc (0:ℝ) 1 := ⟨H.recovery,by linarith [H.parameter.2]⟩
  have hp := h.split.1.trans h.split.2
  have hd := H.in_diff hr
  exact ⟨h.fixed.symm ▸ hd,h.split,h.periodic,h.fixed.symm ▸ hf,
    hf.smooth_density h.periodic hp H.coupling hb H.small hd.1,h.peak,h.inc,h.dec⟩

theorem unstable (hr : R ∈ band M Rm ε) :
    (B.select K b a ε d R).unstable K b a ε := by
  have hc := H.charts hr (H.in_slab hr)
  rw [H.fit_cell hr] at hc
  obtain ⟨h⟩ := hc
  exact h.unstable (H.periodic hr) (H.shape hr).fixed rfl (H.posed hr)

theorem diameter (hr : R ∈ band M Rm ε) :
    (B.select K b a ε d R).diameterBounds (Lower K b c) (Upper K b C L) R := by
  let q := B.select K b a ε d R
  have hq := H.periodic hr
  have hl : Lower K b c ≤ 1 := min_le_left _ _
  have hu : 2*C ≤ Upper K b C L := le_max_left _ _
  have hp := (H.in_radius hr).1.le
  refine ⟨?_,hq.lower_diameter ?_⟩
  · intro s hs t ht
    have hn := H.excursions.near _ (H.in_slab hr) R (H.in_broad hr) H.coupling (H.in_diff hr).1
    have hh := (w₂_triangle _ _ (q.μ t)).trans (add_le_add (hn s hs)
      ((w₂_comm _ _).trans_le (hn t ht)))
    exact hh.trans (by linarith [mul_le_mul_of_nonneg_right hu hp])
  · have ht : q.z (Tilt.geometry K b d) 0 < 0 := (H.shape hr).trough
    rw [hq.z_zero] at ht
    exact (mul_le_of_le_one_left hp hl).trans (sub_neg.mp ht).le

end Slice
end KineticCanards.Branch
