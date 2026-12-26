module
public import Solution.VarianceReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A first integral with exact residual for nonautonomous variance paths. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

variable {z R Rm : ℝ}
namespace Problem
variable (P : Problem K b R)

def Γ (p : ℝ × ℝ) := 2*(b+P.G p)/P.B b p
def drift (p : ℝ × ℝ) (v : ℝ) := 2*(P.cov p-(b+P.G p)*v)

theorem gamma_smooth : ContDiff ℝ ∞ P.Γ :=
  (contDiff_const.mul (contDiff_const.add P.g_smooth)).div (P.b_smooth b)
    fun p => (P.b_pos b p).ne'

theorem gamma_pos (p : ℝ × ℝ) : 0 < P.Γ p :=
  div_pos (mul_pos two_pos (add_pos P.bp (P.g_pos _))) (P.b_pos _ _)

theorem speed_drift (p : ℝ × ℝ) (t : ℝ) :
    P.B b p * (P.Γ p * (P.θ p-t)) = P.drift p t := by
  have hb' := P.b_pos b p
  have hg := add_pos P.bp (P.g_pos p)
  unfold Γ θ drift
  field_simp

theorem data_h (σ z : ℝ) : P.data.h (P.coord (σ,z)) = P.H b (σ,z) := by
  change P.H b (σ,P.inv (σ,P.F (σ,z))) = _
  rw [P.inv_apply]

theorem data_Q (σ z : ℝ) :
    P.data.Q (P.coord (σ,z)) = factor K b * (P.θ (σ,z)-P.center σ) := by
  change factor K b * (P.θ (σ,P.inv (σ,P.F (σ,z)))-P.center σ) = _
  rw [P.inv_apply]

theorem weight_deriv (σ z : ℝ) :
    HasDerivAt (along P.W σ) (P.W (σ,z)*P.Γ (σ,z)) z := by
  convert! (P.data.wd σ (P.F (σ,z))).comp z (right_deriv P.smooth σ z) using 1
  rw [mul_assoc,Γ,← P.h_rate,← P.data_h]
  rfl

theorem shift_deriv (σ z : ℝ) :
    HasDerivAt (along P.shift σ) (P.W (σ,z)*P.Γ (σ,z)*(P.θ (σ,z)-P.center σ)) z := by
  have hf := P.fp
  have hd : HasDerivAt (along P.data.N σ) (P.data.h (P.coord (σ,z))*P.W (σ,z)*
      P.data.Q (P.coord (σ,z))) (P.F (σ,z)) := (P.data.basis σ).flux _
  convert! (hd.comp z (right_deriv P.smooth σ z)).div_const (factor K b) using 1
  rw [P.data_Q,P.data_h,Γ,← P.h_rate]
  field_simp

theorem derivative {Z V : ℝ → ℝ} {t r w : ℝ}
    (hd : HasDerivAt Z r t) (hv : HasDerivAt V w t) (σ : ℝ) :
    HasDerivAt (fun y => P.invariant (σ,Z y) (V y))
      (P.W (σ,Z t)*(w-r*(P.Γ (σ,Z t)*(P.θ (σ,Z t)-V t)))) t := by
  convert! (((((P.weight_deriv σ _).comp t hd).mul (hv.sub_const (P.center σ))).const_add
    (P.center σ)).sub ((P.shift_deriv σ _).comp t hd)) using 1
  simp only [Function.comp_apply,along]
  ring

def orbit (σ T z : ℝ) := P.center σ + (T-P.center σ+P.shift (σ,z))/P.W (σ,z)

theorem orbit_iff (σ T z v : ℝ) :
    P.invariant (σ,z) v = T ↔ v = P.orbit σ T z := by
  have hw : 0 < P.W (σ,z) := exp_pos _
  unfold invariant orbit
  rw [← sub_eq_iff_eq_add',eq_div_iff hw.ne']
  constructor <;> intro h <;> linarith

theorem solves (σ T z : ℝ) :
    HasDerivAt (P.orbit σ T) (P.Γ (σ,z)*(P.θ (σ,z)-P.orbit σ T z)) z := by
  have hw : 0 < P.W (σ,z) := exp_pos _
  convert! ((((P.shift_deriv σ z).const_add (T-P.center σ)).div
    (P.weight_deriv σ z) hw.ne').const_add (P.center σ)) using 1
  simp only [along,orbit]
  field_simp
  ring

theorem periodic {w : ℝ} (he : P.F (σ,w) = -P.F (σ,z)) :
    P.orbit σ (P.τ (σ,z)) w = P.orbit σ (P.τ (σ,z)) z := by
  symm
  rw [← P.orbit_iff,P.affine he,(P.orbit_iff _ _ _ _).mpr rfl]
  ring

end Problem
end KineticCanards.Variance
