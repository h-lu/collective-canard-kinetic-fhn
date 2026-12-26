module
public import Solution.PhaseIsolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Phase separation with the Poisson observable. In the limit its
instantaneous speed vanishes. No derivative of the voltage mean is needed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology
namespace KineticCanards
open Rise Gibbs

theorem EvolvesOn.local_bound {A B : ℝ → ℝ} {t C : ℝ} (h : EvolvesOn univ A B)
    (hb : ∀ᶠ s in 𝓝 t, |B s| ≤ C) : ∀ᶠ s in 𝓝 t, |A s - A t| ≤ C*|s-t| := by
  obtain ⟨δ,hδ,hb'⟩ := Metric.eventually_nhds_iff.mp hb
  filter_upwards [Ioo_mem_nhds (show t-δ < t by linarith) (show t < t+δ by linarith)] with s hs
  rw [h t (mem_univ _) s (mem_univ _), ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  rw [Real.norm_eq_abs]
  apply hb'
  rw [Real.dist_eq,abs_lt]
  rcases mem_uIcc.mp (uIoc_subset_uIcc hr) with ⟨hl,hu⟩ | ⟨hl,hu⟩ <;>
    constructor <;> linarith [hs.1,hs.2]

theorem lower_of_deriv {f : ℝ → ℝ} {v t B : ℝ} (hf : HasDerivAt f v t) (h : B < v) :
    ∀ᶠ s in 𝓝 t, B*|s-t| ≤ |f s - f t| := by
  have he := hf.tendsto_slope.abs.eventually (lt_mem_nhds (h.trans_le (le_abs_self _)))
  filter_upwards [eventually_nhdsWithin_iff.mp he] with s hs
  by_cases hst : s = t
  · simp [hst]
  have hl := hs hst
  rw [slope_def_field,abs_div] at hl
  exact ((lt_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hst))).mp hl).le

namespace Cycle.periodic
variable {K b a ε R t m A : ℝ} {g : Geometry} {q : Cycle}
    (hq : q.periodic g K b a ε R) (hε : 0 < ε)
    (hw : wellPosed K b a ε q.D) (ht : t ∈ Ioo 0 q.peak)
include hq hε hw ht

theorem off_shift (hv : 0 < x (q.μ t)+a-b*y (q.μ t)) :
    ∃ δ > 0, ∀ h ∈ Ioo 0 δ, 0 < q.distance (shifted h (q.μ t)) := by
  have hp := mul_pos hε hv
  obtain ⟨δ,hδ,h⟩ := hq.localize hw ht (lower_of_deriv (hq.hasDerivAt_y t) (half_lt_self hp))
  refine ⟨δ,hδ,?_⟩
  intro k hk
  obtain ⟨s,hs,he⟩ := hq.min_phase (shifted k (q.μ t))
  have hl := h _ (by rw [w₂_shifted,abs_of_pos hk.1]; exact hk.2) s hs he
  by_contra! hn
  have he' := w₂_eq_zero.mp (le_antisymm (he.symm.trans_le hn) (w₂_nonneg _ _))
  rw [← he',y_shifted,sub_self,abs_zero] at hl
  have hst := sub_eq_zero.mp (abs_nonpos_iff.mp
    (nonpos_of_mul_nonpos_right hl (half_pos hp)))
  rw [hst] at he'
  have hh := w₂_shifted k (q.μ t)
  rw [he',w₂_self,abs_of_pos hk.1] at hh
  exact hk.1.ne hh

theorem level_distance (hK : 128 ≤ K) (hd : 0 < q.D) (hA : 0 < A)
    (hv : A*((3*K+2)*W₂ (q.μ t) (base hK hd m)) < x (q.μ t)+a-b*y (q.μ t)) :
    let L := level K q.D m (Tilt.graph K q.D m)
    ∃ δ > 0, ∀ ν : Law, W₂ ν (q.μ t) < δ →
      A*ε*|L ν-L (q.μ t)| ≤ |y ν-y (q.μ t)| + (1+2*A*ε)*q.distance ν := by
  let L := level K q.D m (Tilt.graph K q.D m)
  let F := fun s => (3*K+2)*W₂ (q.μ s) (base hK hd m)
  have hc : Continuous F := by
    simp only [F,w₂_dist]
    exact continuous_const.mul (hq.μ_continuous.dist continuous_const)
  have hi : F t < (x (q.μ t)+a-b*y (q.μ t))/A :=
    (lt_div_iff₀' hA).mpr hv
  obtain ⟨B,hl,hu⟩ := exists_between hi
  have hf := (flux_evolution hK hd (m := m) rfl .entire hq.2.2.2.1).1
  have hb := hf.local_bound (C := B) (t := t)
    (((hc.tendsto t).eventually (gt_mem_nhds hl)).mono fun s hs =>
      (flux_bound hK hd rfl (q.μ s)).trans (le_of_lt hs))
  have hy := lower_of_deriv (hq.hasDerivAt_y t)
    (mul_lt_mul_of_pos_left ((lt_div_iff₀' hA).mp hu) hε)
  have hs : ∀ᶠ s in 𝓝 t, A*ε*|L (q.μ s)-L (q.μ t)| ≤ |y (q.μ s)-y (q.μ t)| := by
    filter_upwards [hb,hy] with s hs hs'
    unfold L
    linarith [mul_le_mul_of_nonneg_left hs (mul_pos hA hε).le]
  obtain ⟨δ,hδ,h⟩ := hq.localize hw ht hs
  refine ⟨δ,hδ,?_⟩
  intro ν hν
  obtain ⟨s,hst,he⟩ := hq.min_phase ν
  have h₁ := h ν hν s hst he
  have h₂ := (abs_sub_le (L ν) (L (q.μ s)) (L (q.μ t))).trans (add_le_add_left
    (level_lip hK hd (m := m) rfl ν (q.μ s)) _)
  have h₃ := (abs_sub_le (y (q.μ s)) (y ν) (y (q.μ t))).trans
    (add_le_add_left (y_bound (q.μ s) ν) _)
  rw [w₂_comm (q.μ s)] at h₃
  change A*ε*|L ν-L (q.μ t)| ≤ _
  rw [he]
  linarith [mul_le_mul_of_nonneg_left h₂ (mul_pos hA hε).le]

end Cycle.periodic
end KineticCanards
