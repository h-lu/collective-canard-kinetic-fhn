module
public import Solution.WaveOperator
import Mathlib.Tactic.Ring

/-! The weak equation in frequency variables. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

def timeOp (K b a ε D : ℝ) (μ : ℝ → Law) (V : Plane → ℝ) (t : ℝ) (k : Plane) : ℂ :=
  coeff μ (spatial K b a ε D 0 V) t k + ↑(K*x (μ t)) * coeff μ (dV V) t k -
  ↑D * (k 0 : ℂ)^2 * coeff μ V t k +
  I*((k 0 : ℂ) * (coeff μ (fun p => voltageDrift K 0 p * V p) t k +
    ↑(K*x (μ t))*coeff μ V t k + 2*↑D*coeff μ (dV V) t k) +
  (k 1 : ℂ)*coeff μ (fun p => recoveryDrift b a ε p * V p) t k)

theorem shift_mode (h : Mode V) (K b a ε D m : ℝ) (k : Plane) :
    Mode (shiftTerm K b a ε D m V k) :=
  ((Mode.const (k 0)).mul (((Mode.voltage K m).mul h).add
    ((Mode.const (2*D)).mul h.dv))).add
    ((Mode.const (k 1)).mul ((Mode.recovery b a ε).mul h))

theorem diff_mode (h : Mode V) (K b a ε D m : ℝ) (k : Plane) :
    Mode (diffTerm K b a ε D m V k) :=
  (h.op _ _ _ _ _ _).sub ((Mode.const _).mul h)

theorem coeff_smul (μ : ℝ → Law) (V : Plane → ℝ) (t : ℝ) (k : Plane) (r : ℝ) :
    coeff μ (fun p => r*V p) t k = (r:ℂ)*coeff μ V t k := by
  simp only [coeff,Complex.ofReal_mul,mul_assoc,integral_const_mul]

variable (H : MomentFlow K b a ε D μ) (h : Mode V)
include H h

theorem coeff_add (g : Mode W) (t : ℝ) (k : Plane) :
    coeff μ (fun p => V p + W p) t k = coeff μ V t k + coeff μ W t k := by
  simp only [coeff,Complex.ofReal_add,add_mul,integral_add (int_wave H h t k) (int_wave H g t k)]

theorem coeff_sub (g : Mode W) (t : ℝ) (k : Plane) :
    coeff μ (fun p => V p - W p) t k = coeff μ V t k - coeff μ W t k := by
  simp only [coeff,Complex.ofReal_sub,sub_mul,integral_sub (int_wave H h t k) (int_wave H g t k)]

theorem timeOp_split (t : ℝ) (k : Plane) :
    timeOp K b a ε D μ V t k =
      coeff μ (diffTerm K b a ε D (x (μ t)) V k) t k +
        I * coeff μ (shiftTerm K b a ε D (x (μ t)) V k) t k := by
  have hs : spatial K b a ε D (x (μ t)) V =
      fun p => spatial K b a ε D 0 V p + K*x (μ t)*dV V p :=
    funext fun p => spatial_split _ _ _ _ _ _ _ p
  have hv : (fun p => voltageDrift K (x (μ t)) p * V p) =
      fun p => voltageDrift K 0 p * V p + K*x (μ t)*V p := by
    ext p
    unfold voltageDrift
    ring
  unfold diffTerm shiftTerm timeOp
  rw [coeff_sub H (h.op _ _ _ _ _ _) ((Mode.const _).mul h), hs,
    coeff_add H (h.op _ _ _ _ _ _) ((Mode.const _).mul h.dv),
    coeff_add H ((Mode.const _).mul (((Mode.voltage K _).mul h).add
      ((Mode.const _).mul h.dv))) ((Mode.const _).mul ((Mode.recovery b a ε).mul h))]
  simp only [coeff_smul]
  rw [coeff_add H ((Mode.voltage K _).mul h) ((Mode.const _).mul h.dv), hv,
    coeff_add H ((Mode.voltage K 0).mul h) ((Mode.const _).mul h)]
  simp only [coeff_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]

theorem time_deriv (t : ℝ) (k : Plane) :
    HasDerivAt (fun s => coeff μ V s k) (timeOp K b a ε D μ V t k) t := by
  have hc := h.mul (dot_mode k).cos
  have hs := h.mul (dot_mode k).sin
  simp_rw [coeff_split H h]
  convert (H.derivative hc t).ofReal_comp.add ((H.derivative hs t).ofReal_comp.mul_const I) using 1
  rw [timeOp_split H h]
  unfold applied observable coeff
  rw [← integral_complex_ofReal,← integral_complex_ofReal,← integral_mul_const,
    ← integral_add ((hc.op _ _ _ _ _ _).integrable H.all t).ofReal
      (((hs.op _ _ _ _ _ _).integrable H.all t).ofReal.mul_const _),
    ← integral_const_mul,
    ← integral_add (int_wave H (diff_mode h _ _ _ _ _ _ k) t k)
      ((int_wave H (shift_mode h _ _ _ _ _ _ k) t k).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun p => (op_pair h _ _ _ _ _ _ k p).symm)

end KineticCanards.Transform
