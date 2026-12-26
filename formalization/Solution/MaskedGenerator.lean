module
public import Solution.WindowTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact product formula and the part controlled by the tail. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KineticCanards.Dual

def mask (n : ℕ) (V : Plane → ℝ) (p : Plane) := V p * window n p

def mainOp (n : ℕ) (K b a ε D m : ℝ) (V : Plane → ℝ) (p : Plane) :=
  spatial K b a ε D m V p * window n p

variable {F G V : Plane → ℝ} {A B M m : ℝ}
theorem mask_test (n : ℕ) (hv : ContDiff ℝ ∞ V) : Test (mask n V) := (window_test n).mul hv

theorem main_test (n : ℕ) (K b a ε D m : ℝ) (hv : ContDiff ℝ ∞ V) :
    Test (mainOp n K b a ε D m V) := by
  have hd : ContDiff ℝ ∞ (dV V) := partial_smooth hv _
  have hw : ContDiff ℝ ∞ (dW V) := partial_smooth hv _
  have hj : ContDiff ℝ ∞ (dV (dV V)) := partial_smooth hd _
  apply (window_test n).mul (ψ := spatial K b a ε D m V)
  unfold spatial f
  fun_prop

theorem spatial_product (K b a ε D m : ℝ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (p : Plane) :
    spatial K b a ε D m (fun x => F x * G x) p =
    spatial K b a ε D m F p * G p + F p * spatial K b a ε D m G p + 2*D*dV F p*dV G p := by
  unfold spatial dV dW
  rw [partial_mul hF hG,partial_mul hF hG,
    partial_add ((partial_smooth hF _).mul hG) (hF.mul (partial_smooth hG _)),
    partial_mul (partial_smooth hF _) hG,partial_mul hF (partial_smooth hG _)]
  ring

theorem tail_dominates (n : ℕ) (K b a ε D : ℝ) (hm : |m| ≤ M) (p : Plane) :
    |spatial K b a ε D m (window n) p| + 2*|D| * |dV (window n) p| ≤ tail K b a ε D M n p := by
  rw [spatial_split,tail,add_mul (|K| * |M|),← add_assoc]
  apply add_le_add _ le_rfl
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm.trans (le_abs_self _))
    (abs_nonneg _)) (abs_nonneg _)

theorem product_error (n : ℕ) (K b a ε D : ℝ) (hm : |m| ≤ M) (hv : Jet 1 A V) (p : Plane) :
    |spatial K b a ε D m (mask n V) p - mainOp n K b a ε D m V p| ≤
      A * tail K b a ε D M n p := by
  unfold mask
  rw [spatial_product _ _ _ _ _ _ hv.smooth (window_test n).smooth,mainOp,
    add_sub_right_comm,add_sub_cancel_left]
  refine (abs_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (tail_dominates n K b a ε D hm p) hv.nonneg))
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_add]
  apply add_le_add (mul_le_mul_of_nonneg_right (hv.le _) (abs_nonneg _))
  rw [mul_comm (2*|D|),mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hv.diff axisV).le _) (by positivity)

theorem expect_error (n : ℕ) (K b a ε D : ℝ) (hm : |m| ≤ M) (hv : Jet 1 A V) (q : Law) :
    |(∫ p, spatial K b a ε D m (mask n V) p ∂q.val) -
      (∫ p, mainOp n K b a ε D m V p ∂q.val)| ≤
    A * ∫ p, tail K b a ε D M n p ∂q.val := by
  rw [← integral_sub (((mask_test n hv.smooth).spatial_test _ _ _ _ _ _).integrable q)
    ((main_test n K b a ε D m hv.smooth).integrable q),← Real.norm_eq_abs,← integral_const_mul]
  exact norm_integral_le_of_norm_le ((tail_int K b a ε D M n q).const_mul _)
    (ae_of_all _ (product_error n K b a ε D hm hv))

theorem main_variation (n : ℕ) (K b a ε D m r : ℝ) (hv : Jet 3 B V) (q : Law) :
    |(∫ p, mainOp n K b a ε D m V p ∂q.val) -
      (∫ p, mainOp n K b a ε D r V p ∂q.val)| ≤ B * (|K| * |m-r|) := by
  rw [← integral_sub ((main_test n K b a ε D m hv.smooth).integrable q)
      ((main_test n K b a ε D r hv.smooth).integrable q)]
  apply integral_bound
  intro p
  rw [mainOp,mainOp,← sub_mul,abs_mul]
  apply (mul_le_of_le_one_right (abs_nonneg _) (window_le _ _)).trans
  rw [show spatial K b a ε D m V p - spatial K b a ε D r V p =
    dV V p * (K*(m-r)) by unfold spatial; ring,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hv.diff axisV).le _) (by positivity)

end KineticCanards.Dual
