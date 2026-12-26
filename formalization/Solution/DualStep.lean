module
public import Solution.JetTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A deterministic approximation of the generator on tests by the
average of two compositions. Its error is explicit and uniform over the
whole bounded class of terminal tests. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace KineticCanards.Dual

def kick (D h : ℝ) := √(2*D*h)

def step (F G : Plane → ℝ) (D h : ℝ) (V : Plane → ℝ) (p : Plane) :=
  (1/2:ℝ)*(V (advance F G h (kick D h) p) + V (advance F G h (-(kick D h)) p))

def remainder (D M h : ℝ) := 2*M*(kick D h + h*M) + 4*D*kick D h

theorem remainder_cont (D M : ℝ) : Continuous (remainder D M) := by
  unfold remainder kick
  fun_prop

@[simp] theorem remainder_zero (D M : ℝ) : remainder D M 0 = 0 := by simp [remainder,kick]

theorem remainder_nonneg {D M h : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ M) (hh : 0 ≤ h) :
    0 ≤ remainder D M h := by unfold remainder kick; positivity

variable {F G V : Plane → ℝ} {h D A B C M : ℝ}

theorem step_jet (H : Stable C F G) (hv : Jet 3 B V) (hh : 0 ≤ h) (D : ℝ) :
    Jet 3 (exp (24*C*h)*B) (step F G D h V) := by
  have hu := advance_higher H (le_refl 3) hv hh
  apply (((hu (kick D h)).add (hu (-kick D h))).mul_left (by norm_num : (0:ℝ) ≤ 1/2)).mono
  rw [show 24*C*h = (↑(3:ℕ):ℝ)*(8*C*h) by norm_num; ring,exp_nat_mul]
  have hc := (H.jets _ axisV).1.nonneg
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1+8*C*h)
    (show 1+8*C*h ≤ exp (8*C*h) by linarith [add_one_le_exp (8*C*h)]) 3
  linarith [mul_le_mul_of_nonneg_right he hv.nonneg]

theorem step_first (H : Stable C F G) (hv : Jet 1 A V) (hh : 0 ≤ h) (hs : h*C ≤ 1) (D : ℝ) :
    Jet 1 (exp h * A) (step F G D h V) := by
  have hu := advance_first H hv hh hs
  apply (((hu (kick D h)).add (hu (-kick D h))).mul_left (by norm_num : (0:ℝ) ≤ 1/2)).mono
  linarith [mul_le_mul_of_nonneg_right (add_one_le_exp h) hv.nonneg]

theorem advance_error (hv : Jet 2 B V) (hh : 0 ≤ h) (p : Plane)
    (hm : |F p|+|G p| ≤ M) (k : ℝ) :
    |V (advance F G h k p) - V (shift k p) - h*(F p*dV V p+G p*dW V p)| ≤
      h*M * (2*B*(|k|+h*M)) := by
  have he : advance F G h k p = shift k p + point (h*F p) (h*G p) := by
    rw [advance_eq,shift_add,shift_add,add_right_comm]
    congr 1
    ext i
    fin_cases i <;> simp
  have hu := hv.ray_error p (shift k p) (h*F p) (h*G p)
  rw [dist_shift,abs_mul,abs_mul,abs_of_nonneg hh,← mul_add,
    mul_assoc h,mul_assoc h,← mul_add,← he] at hu
  have ht := mul_le_mul_of_nonneg_left hm hh
  have hb := hv.nonneg
  have hM : 0 ≤ M := le_trans (by positivity) hm
  exact hu.trans (mul_le_mul ht (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht)
    (by positivity)) (by positivity) (by positivity))

theorem signed_error (hv : Jet 3 B V) (hh : 0 ≤ h) (hD : 0 ≤ D) (p : Plane)
    (hm : |F p|+|G p| ≤ M) {k : ℝ} (hk : |k| = kick D h) :
    |V (advance F G h k p) - V p - h*(F p*dV V p+G p*dW V p+D*dV (dV V) p) - k*dV V p| ≤
      B * remainder D M h * h := by
  have h₁ := advance_error hv.lower hh p hm k
  have h₂ := hv.voltage_error p k
  have he : (kick D h)^2 = 2*D*h := Real.sq_sqrt (by positivity)
  have he' : k^2 = 2*D*h := by rw [← sq_abs,hk,he]
  have he'' : (kick D h)^3 = 2*D*h*kick D h := by rw [pow_succ,he]
  rw [hk] at h₁
  rw [he',hk,he''] at h₂
  have ht := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  unfold remainder
  convert! ht using 1
  · congr 1
    ring
  · ring

theorem step_error (hv : Jet 3 B V) (hh : 0 ≤ h) (hD : 0 ≤ D) (p : Plane)
    (hm : |F p|+|G p| ≤ M) :
    |step F G D h V p - V p - h*(F p*dV V p+G p*dW V p+D*dV (dV V) p)| ≤
      B * remainder D M h * h := by
  have hk : 0 ≤ kick D h := sqrt_nonneg _
  have hp := signed_error hv hh hD p hm (abs_of_nonneg hk)
  have hn := signed_error hv hh hD p hm (show |-(kick D h)| = kick D h by
    rw [abs_neg,abs_of_nonneg hk])
  unfold step
  rw [abs_le] at hp hn ⊢
  constructor <;> linarith

end KineticCanards.Dual
