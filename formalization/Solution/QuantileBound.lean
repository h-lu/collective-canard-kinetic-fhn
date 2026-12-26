module
public import Solution.DensityScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Order and displacement of a monotone coupling. A translated density
ratio changes sign relative to 1 at most once, so the two distribution
functions are ordered on the entire line.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace KineticCanards.Gibbs

theorem nonneg_of_single_crossing {F H G : ℝ → ℝ} (hd : ∀ t, HasDerivAt F (H t) t)
    (h₀ : Tendsto F atBot (𝓝 0)) (h₁ : Tendsto F atTop (𝓝 0)) (hm : Antitone G)
    (hs : ∀ x, 0 ≤ G x ↔ 0 ≤ H x) (x : ℝ) : 0 ≤ F x := by
  have hf : Differentiable ℝ F := fun t => (hd t).differentiableAt
  by_cases h : 0 ≤ G x
  · have hinc : MonotoneOn F (Iic x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Iic _) hf.continuous.continuousOn hf.differentiableOn
      intro t ht
      rw [(hd t).deriv]
      exact (hs t).mp (h.trans (hm (interior_subset ht : t ∈ Iic x)))
    exact le_of_tendsto h₀ (eventually_of_mem (Iic_mem_atBot x)
      (fun t ht => hinc ht (mem_Iic.mpr le_rfl) ht))
  · have hdec : AntitoneOn F (Ici x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn hf.differentiableOn
      intro t ht
      rw [(hd t).deriv]
      exact (lt_of_not_ge fun h' => h (((hs t).mpr h').trans
        (hm (interior_subset ht : t ∈ Ici x)))).le
    exact le_of_tendsto h₁ (eventually_of_mem (Ici_mem_atTop x)
      (fun t ht => hdec (mem_Ici.mpr le_rfl) ht ht))

variable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D)
include hK hd

theorem cdf_compare {m w n r h : ℝ} (hh : 0 ≤ h) (hin : (K*m-w) - (K*n-r) ≤ (K-1)*h)
    (x : ℝ) : cdf (voltage K D n r) x ≤ cdf (voltage K D m w) (x+h) := by
  let F := fun t => cdf (voltage K D m w) (t+h) - cdf (voltage K D n r) t
  have hderiv (t : ℝ) : HasDerivAt F (ρ K D m w (t+h) - ρ K D n r t) t := by
    simpa only [mul_one] using! ((cdf_deriv hK hd m w (t+h)).comp t
      ((hasDerivAt_id' t).add_const h)).sub (cdf_deriv hK hd n r t)
  have h₀ : Tendsto F atBot (𝓝 0) := by
    simpa only [sub_zero] using! ((tendsto_cdf_atBot (voltage K D m w)).comp
      (tendsto_atBot_add_const_right _ h tendsto_id)).sub (tendsto_cdf_atBot (voltage K D n r))
  have h₁ : Tendsto F atTop (𝓝 0) := by
    simpa only [sub_self] using! ((tendsto_cdf_atTop (voltage K D m w)).comp
      (tendsto_atTop_add_const_right _ h tendsto_id)).sub (tendsto_cdf_atTop (voltage K D n r))
  apply sub_nonneg.mp
  apply nonneg_of_single_crossing hderiv h₀ h₁ (logRatio_anti hK hd hh hin) _ x
  intro t
  rw [sub_nonneg, sub_nonneg, log_le_log_iff (ρ_pos hK hd _ _ _) (ρ_pos hK hd _ _ _)]

theorem quantile_compare {m w n r h : ℝ} (hh : 0 ≤ h)
    (hin : (K*m-w) - (K*n-r) ≤ (K-1)*h) (u : ℝ) :
    quantile K D m w u ≤ quantile K D n r u + h := by
  by_cases hu : u ∈ Ioo (0:ℝ) 1
  · rw [quantile_le hK hd m w hu]
    exact (cdf_quantile hK hd n r hu).symm.trans_le (cdf_compare hK hd hh hin _)
  · rw [quantile_out hK hd _ _ hu,quantile_out hK hd _ _ hu]
    exact le_add_of_nonneg_right hh

theorem quantile_mono {m w n r : ℝ} (hin : K*m-w ≤ K*n-r) (u : ℝ) :
    quantile K D m w u ≤ quantile K D n r u := by
  simpa only [add_zero] using quantile_compare hK hd (m := m) (w := w) (n := n) (r := r)
    (h := 0) le_rfl (by linarith) u

theorem quantile_displacement (m w n r u : ℝ) :
    |quantile K D m w u - quantile K D n r u| ≤ |(K*m-w) - (K*n-r)| / (K-1) := by
  have hk : 0 < K-1 := by linarith
  have hh := div_nonneg (abs_nonneg ((K*m-w) - (K*n-r))) hk.le
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    exact quantile_compare hK hd hh (by rw [mul_div_cancel₀ _ hk.ne']; exact le_abs_self _) u
  · rw [sub_le_iff_le_add']
    exact quantile_compare hK hd hh (by rw [mul_div_cancel₀ _ hk.ne',abs_sub_comm]; exact le_abs_self _) u

end KineticCanards.Gibbs
