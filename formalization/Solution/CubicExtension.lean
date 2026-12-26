module
public import Solution.JetBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A monotone extension of the cubic, agreeing with it wherever the
cutoff is nonzero. The first derivative is a nonnegative smooth test. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace KineticCanards.Dual
open KineticCanards.Trunc

def window (n : ℕ) := separated (cut n) (cut n)
def curvature (n : ℕ) (r : ℝ) := r^2 * cut (2*n+1) r
def primitive (n : ℕ) (v : ℝ) := ∫ r in (0:ℝ)..v, curvature n r

theorem window_test (n : ℕ) : Test (window n) := (cut_test _).separated_test (cut_test _)
theorem window_le (n : ℕ) (p : Plane) : |window n p| ≤ 1 := by
  rw [window,separated,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le _ _)).trans (cut_le _ _)

theorem curvature_test (n : ℕ) : Test (curvature n) :=
  (cut_test _).mul (ψ := fun r => r^2) (by fun_prop)

theorem curvature_nonneg (n : ℕ) (r : ℝ) : 0 ≤ curvature n r := mul_nonneg (sq_nonneg _) bump.nonneg

theorem primitive_deriv (n : ℕ) (v : ℝ) : HasDerivAt (primitive n) (curvature n v) v :=
  intervalIntegral.integral_hasDerivAt_right ((curvature_test n).cont.intervalIntegrable _ _)
    ((curvature_test n).cont.stronglyMeasurableAtFilter _ _) (curvature_test n).cont.continuousAt

theorem primitive_smooth (n : ℕ) : ContDiff ℝ ∞ (primitive n) := by
  have he : deriv (primitive n) = curvature n := funext fun v => (primitive_deriv n v).deriv
  exact contDiff_infty_iff_deriv.mpr ⟨fun x => (primitive_deriv n x).differentiableAt,
    he.symm ▸ (curvature_test n).smooth⟩

theorem cut_support {n : ℕ} {v : ℝ} (hv : cut n v ≠ 0) : |v| ≤ 2*((n:ℝ)+1) := by
  by_contra! he
  apply hv
  apply bump.zero_of_le_dist
  change (2:ℝ) ≤ dist (k n * v) 0
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (k_pos n),Trunc.k,← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  exact he.le

theorem curvature_exact {n : ℕ} {v : ℝ} (hv : cut n v ≠ 0) (r : ℝ) (hr : r ∈ uIcc 0 v) :
    curvature n r = r^2 := by
  have h' : |r| ≤ |v| := by
    rcases le_total 0 v with hp | hp
    · rw [uIcc_of_le hp] at hr
      rw [abs_of_nonneg hr.1,abs_of_nonneg hp]
      exact hr.2
    rw [uIcc_of_ge hp] at hr
    rw [abs_of_nonpos hr.2,abs_of_nonpos hp]
    exact neg_le_neg hr.1
  have h : cut (2*n+1) r = 1 := by
    apply bump.one_of_mem_closedBall
    change dist (k _ * r) 0 ≤ (1:ℝ)
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (k_pos _),Trunc.k,inv_mul_le_iff₀ (by positivity)]
    push_cast
    linarith [cut_support hv]
  rw [curvature,h,mul_one]

theorem primitive_exact {n : ℕ} {v : ℝ} (hv : cut n v ≠ 0) :
    primitive n v = v^3/3 := by
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ => x^3/3) (r^2) r := by
    convert! ((hasDerivAt_id' r).pow 3).div_const 3 using 1
    norm_num
  rw [primitive,intervalIntegral.integral_congr (f := curvature n) (g := fun x => x^2)
    (fun r hr => curvature_exact hv r hr),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
      ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _)]
  simp

theorem window_exact {n : ℕ} {p : Plane} (hp : window n p ≠ 0) :
    primitive n (p 0) = (p 0)^3/3 :=
  primitive_exact (mul_ne_zero_iff.mp hp).1

end KineticCanards.Dual
