module
public import Solution.RiseLevel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two terms left by the Poisson equation are a scalar feedback
and an observable whose variation is controlled pathwise. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Rise
open Gibbs

def residual (K D m w n : ℝ) (p : Plane) :=
  (K*(n-m)-(p 1-w))*U K D m w (p 0)

variable {K D m w W ζ : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (hw : w = Tilt.graph K D m)
include hK hd hw

theorem residual_int (n : ℝ) (μ : Law) : Integrable (residual K D m w n) μ.val := by
  let : IsProbabilityMeasure _ := μ.property.1
  have hi : Integrable (fun p : Plane => K*(n-m)-(p 1-w)) μ.val :=
    (integrable_const _).sub ((coordinate_integrable μ 1).sub (integrable_const _))
  exact hi.mul_bdd (U_mem hK hd hw μ).aestronglyMeasurable (c := 101/100)
    (ae_of_all _ fun p => U_bound hK hd m w hw (p 0))

theorem flux_split (n : ℝ) (μ : Law) :
    flux K D m w μ = K*(m-x μ) + K*(x μ-n)*sensitivity K D m w μ +
      ∫ p, residual K D m w n p ∂μ.val := by
  let : IsProbabilityMeasure _ := μ.property.1
  have he (p : Plane) :
      rateAt K D m w (x μ) p = K*(m-p 0) +
        (K*(x μ-n)*U K D m w (p 0)+residual K D m w n p) := by
    unfold rateAt residual
    ring
  have hi : Integrable (fun p => m-p 0) μ.val :=
    (integrable_const _).sub (coordinate_integrable μ 0)
  have hj := (U_mem hK hd hw μ).const_mul (K*(x μ-n))
  have ha : Integrable (fun p => K*(x μ-n)*U K D m w (p 0)+residual K D m w n p) μ.val :=
    hj.add (residual_int hK hd hw n μ)
  unfold flux
  simp_rw [he]
  rw [integral_add (hi.const_mul _) ha,integral_const_mul,
    integral_sub (integrable_const _) (coordinate_integrable μ 0),
    integral_add hj (residual_int hK hd hw n μ),integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul,sensitivity,x,add_assoc]

theorem flux_bound (μ : Law) :
    |flux K D m w μ| ≤ (3*K+2)*W₂ μ (base hK hd m) := by
  let : IsProbabilityMeasure _ := μ.property.1
  have hx := x_bound μ (base hK hd m)
  rw [base_mean] at hx
  have hw' : recovery (base hK hd m) = Measure.dirac w := by rw [base_recovery,hw]
  have hy := deviation_le hw' μ
  have hk : 0 ≤ K := by linarith
  have he : |∫ p, residual K D m w (x μ) p ∂μ.val| ≤
      2*(K*|x μ-m|+∫ p, deviation w p ∂μ.val) := by
    have hi : Integrable (fun p => K*|x μ-m| + deviation w p) μ.val :=
      (integrable_const _).add (integrable_lipschitz (deviation_lip w) μ)
    have hb (p : Plane) : ‖residual K D m w (x μ) p‖ ≤ 2*(K*|x μ-m| + deviation w p) := by
      rw [Real.norm_eq_abs,residual,abs_mul,mul_comm]
      have ha := abs_sub (K*(x μ-m)) (p 1-w)
      rw [abs_mul,abs_of_nonneg hk] at ha
      exact mul_le_mul ((U_bound hK hd _ _ hw _).trans (by norm_num)) ha (abs_nonneg _)
        (by norm_num)
    have hh := norm_integral_le_of_norm_le (hi.const_mul 2) (ae_of_all _ hb)
    rw [integral_const_mul,integral_add (integrable_const _) (integrable_lipschitz
      (deviation_lip w) μ)] at hh
    simpa using hh
  rw [flux_split hK hd hw (x μ),sub_self,mul_zero,zero_mul,add_zero]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hk,abs_sub_comm]
  linarith [mul_le_mul_of_nonneg_left hx hk]

theorem residual_diff (n : ℝ) (p q : Plane)
    (hdx : |p 0-q 0| ≤ 2*W) (hdy : |p 1-q 1| ≤ ζ*W) :
    |residual K D m w n p - residual K D m w n q| ≤
      2*W*(K*|n-m|+ζ)+2*W*deviation w q := by
  have hk : 0 ≤ K := by linarith
  rw [show residual K D m w n p - residual K D m w n q =
    (U K D m w (p 0) - U K D m w (q 0)) * (K*(n-m)-(q 1-w)) -
    (p 1-q 1)*U K D m w (p 0) by unfold residual; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have ha := abs_sub (K*(n-m)) (q 1-w)
  rw [abs_mul,abs_of_nonneg hk] at ha
  have hx := mul_le_mul ((U_sub hK hd m w hw _ _).trans hdx) ha
    (abs_nonneg _) ((abs_nonneg _).trans hdx)
  have hy := mul_le_mul hdy ((U_bound hK hd m w hw (p 0)).trans (by norm_num : 101/100 ≤ (2:ℝ)))
    (abs_nonneg _) ((abs_nonneg _).trans hdy)
  unfold deviation
  linarith

theorem flux_diff {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {X Y : α → Plane} {ν μ : Law} (hx : MeasurePreserving X P ν.val)
    (hy : MeasurePreserving Y P μ.val) (hh : ∀ z, |X z 0 - Y z 0| ≤ 2*W)
    (hh' : ∀ z, |X z 1 - Y z 1| ≤ ζ*W) (hW : 0 ≤ W) :
    K*(x ν-x μ)*(sensitivity K D m w ν-1) -
      2*W*((K+1)*W₂ μ (base hK hd m)+ζ) ≤ flux K D m w ν - flux K D m w μ := by
  have he := compare_observable hx hy (residual_int hK hd hw (x μ) ν)
    (residual_int hK hd hw (x μ) μ) (integrable_lipschitz (deviation_lip w) μ)
    (fun z => residual_diff hK hd hw (x μ) _ _ (hh z) (hh' z))
  have hi := x_bound μ (base hK hd m)
  rw [base_mean] at hi
  have hw' : recovery (base hK hd m) = Measure.dirac w := by rw [base_recovery,hw]
  have hj := deviation_le hw' μ
  have hk : 0 ≤ K := by linarith
  rw [flux_split hK hd hw (x μ),flux_split hK hd hw (x μ) μ]
  linarith [(abs_le.mp he).1,mul_le_mul_of_nonneg_left hj hW,
    mul_le_mul_of_nonneg_left hi (mul_nonneg hW hk)]

end KineticCanards.Rise
