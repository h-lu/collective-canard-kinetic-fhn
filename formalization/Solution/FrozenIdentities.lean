module
public import Solution.FrozenScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Resolvent identities for the covariance and its voltage observable. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

def M (K : ℝ) (F : TestFn) := E K (grad K F)
def N (K : ℝ) (F : TestFn) (p : Base) := -E K (fun y => coord y * solve K F y) p

theorem M_smooth (hK : 128 ≤ K) (h : Regular F) : ContDiff ℝ ∞ (M K F) :=
  E_smooth hK (regular_grad hK h)

theorem N_smooth (hK : 128 ≤ K) (h : Regular F) : ContDiff ℝ ∞ (N K F) :=
  (E_smooth hK (regular_coord.mul (regular_solve hK h))).neg

theorem test_center (hK : 128 ≤ K) (h : Regular F) (g : Regular G)
    (hz : Vanishes K F) (p : Base) :
    E K (fun y => F y*center K G y) p = E K (fun y => F y*G y) p := by
  have hh : E K (fun y => F y*center K G y) p =
      E K (fun y => F y*G y - E K G p*F y) p := by
    apply E_congr
    intro u
    unfold center
    dsimp only
    ring
  rw [hh,E_sub hK (h.mul g) ((constant _).mul h),E_mul,hz.mean]
  ring

theorem M_eq (hK : 128 ≤ K) (h : Regular F) (p : Base) :
    M K F p = -E K (fun y => coord y * F y) p := by
  have hh := symm hK regular_coord (regular_solve hK h) p
  rw [equation hK h,test_center hK regular_coord h (coord_vanishes hK),voltage_coord,
    solve_deriv hK h] at hh
  simp only [one_mul] at hh
  rw [hh,neg_neg]
  rfl

theorem N_eq (hK : 128 ≤ K) (h : Regular F) (p : Base) :
    N K F p = -E K (fun y => solve K coord y * F y) p := by
  have hu := regular_solve hK regular_coord
  have hf := regular_solve hK h
  have ha := symm hK hu hf p
  have hb := symm hK hf hu p
  rw [equation hK h,test_center hK hu h (solve_zero hK regular_coord)] at ha
  rw [equation hK regular_coord,center_coord hK] at hb
  unfold N
  rw [ha]
  simp_rw [mul_comm (coord _) (solve K F _),hb,mul_comm (voltage (solve K F) _) _]

theorem M_coord (hK : 128 ≤ K) (p : Base) : M K coord p = -variance K p := by
  rw [M_eq hK regular_coord]
  simp only [variance,sq]

theorem N_coord (hK : 128 ≤ K) (p : Base) : N K coord p = covariance K p := by
  have hh := symm hK (regular_solve hK regular_coord) (regular_solve hK regular_coord) p
  rw [equation hK regular_coord,center_coord hK,solve_deriv hK regular_coord] at hh
  rw [N_eq hK regular_coord,hh,neg_neg]
  simp only [covariance,sq]

theorem variance_pos (hK : 128 ≤ K) (p : Base) : 0 < variance K p :=
  lt_of_le_of_ne (E_nonneg hK (fun _ => sq_nonneg _))
    (right_ne_zero_of_mul_eq_one (stiffness_identity hK p)).symm

theorem cov_lower (hK : 128 ≤ K) (p : Base) : variance K p ^ 2 ≤ covariance K p := by
  let v := variance K p
  let H := grad K coord
  have hh := regular_grad hK regular_coord
  have he : 0 ≤ E K (fun y => H y^2 + 2*v*H y + v^2) p := by
    apply E_nonneg hK
    intro u
    nlinarith [sq_nonneg (H (p,u)+v)]
  have hl : E K H p = -v := M_coord hK p
  have hu : Regular H := hh
  rw [E_add hK ((hu.pow 2).add ((constant _).mul hu)) (constant _),
    E_add hK (hu.pow 2) ((constant _).mul hu),E_mul,hl,const_mean hK] at he
  change v^2 ≤ E K (fun y => H y^2) p
  linarith

theorem cov_pos (hK : 128 ≤ K) (p : Base) : 0 < covariance K p :=
  (sq_pos_of_pos (variance_pos hK p)).trans_le (cov_lower hK p)

end KineticCanards.Poisson
