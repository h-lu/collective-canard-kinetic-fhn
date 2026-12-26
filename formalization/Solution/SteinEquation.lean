module
public import Solution.SteinKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KineticCanards.Gibbs

def Φ (K D m w v : ℝ) := ∫ r in (0:ℝ)..v, U K D m w r

variable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (m w : ℝ)
include hK hd

theorem gap_deriv (x : ℝ) :
    HasDerivAt (massGap K D m w) ((m-x)*weight K D m w x) x := by
  have hi := gap_integrable hK hd m w
  have hc : Continuous (fun t => (m-t)*weight K D m w t) :=
    (continuous_const.sub continuous_id').mul (weight_cont K D m w)
  have he : massGap K D m w = fun v =>
      (∫ t in x..v, (m-t)*weight K D m w t) + massGap K D m w x := by
    ext v
    rw [massGap,massGap, ← intervalIntegral.integral_Iic_sub_Iic
      hi.integrableOn hi.integrableOn, sub_add_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem U_smooth : ContDiff ℝ ∞ (U K D m w) := by
  have hh : ContDiff ℝ ∞ (massGap K D m w) := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun x => (gap_deriv hK hd m w x).differentiableAt,?_⟩
    rw [show deriv (massGap K D m w) = fun x => (m-x)*weight K D m w x from
      funext fun x => (gap_deriv hK hd m w x).deriv]
    unfold weight
    fun_prop
  exact (contDiff_const.mul hh).div (by unfold weight; fun_prop)
    fun t => (mul_pos hd (weight_pos _ _ _ _ _)).ne'

theorem Φ_deriv (v : ℝ) : HasDerivAt (Φ K D m w) (U K D m w v) v := by
  have hc := (U_smooth hK hd m w).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem deriv_Φ : deriv (Φ K D m w) = U K D m w :=
  funext fun v => (Φ_deriv hK hd m w v).deriv

theorem Φ_smooth : ContDiff ℝ ∞ (Φ K D m w) :=
  contDiff_infty_iff_deriv.mpr ⟨fun v => (Φ_deriv hK hd m w v).differentiableAt,
    by rw [deriv_Φ hK hd]; exact U_smooth hK hd m w⟩

theorem stein (v : ℝ) :
    D * deriv (U K D m w) v + force K m w v * U K D m w v = K * (m-v) := by
  have hg := weight_pos K D m w v
  have h := ((gap_deriv hK hd m w v).const_mul K).div
    (weighted_deriv hd m w v) (mul_pos hd hg).ne'
  rw [show deriv (U K D m w) v = _ from h.deriv, U]
  field_simp
  ring

variable (hw : w = Tilt.graph K D m)
include hw

theorem U_nonneg (v : ℝ) : 0 ≤ U K D m w v :=
  div_nonneg (mul_nonneg (by linarith) (massGap_nonneg hK hd _ _ hw v))
    (mul_pos hd (weight_pos _ _ _ _ _)).le

theorem U_le (v : ℝ) : (K-1+v^2/4)*U K D m w v ≤ K := by
  rw [U, ← mul_div_assoc, div_le_iff₀ (mul_pos hd (weight_pos _ _ _ _ _)),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (massGap_le hK hd m w hw v) (by linarith)

theorem U_bound (v : ℝ) : |U K D m w v| ≤ 101/100 := by
  have hh := U_nonneg hK hd m w hw v
  rw [abs_of_nonneg hh]
  apply le_of_mul_le_mul_left _ (show 0 < K-1 by linarith)
  linarith [U_le hK hd m w hw v, mul_nonneg (sq_nonneg v) hh]

theorem U_tail (v : ℝ) : U K D m w v ≤ 4*K/(1+v^2) := by
  have hh := U_nonneg hK hd m w hw v
  rw [le_div_iff₀ (by positivity)]
  linarith [U_le hK hd m w hw v,mul_nonneg (sub_nonneg.mpr hK) hh]

end KineticCanards.Gibbs
