module
public import Solution.VoltageMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The multiplier of the velocity error and the affine lag coefficients. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}


def A₁ (K : ℝ) (p : Base) := -E K (shiftDir (solve K H)) p / dH K p
def C₀ (K : ℝ) (p : Base) := N K (kH K) p/dH K p
def C₁ (K : ℝ) (p : Base) := M K (kH K) p/dH K p

theorem A₁_smooth (hK : 128 ≤ K) : ContDiff ℝ ∞ (A₁ K) :=
  (E_smooth hK (regular_solve hK regular_H).shift).neg.div (dH_smooth hK)
    fun _ => (dH_pos hK _).ne'

theorem C₀_smooth (hK : 128 ≤ K) : ContDiff ℝ ∞ (C₀ K) :=
  (N_smooth hK (regular_kH hK)).div (dH_smooth hK) fun _ => (dH_pos hK _).ne'

theorem C₁_smooth (hK : 128 ≤ K) : ContDiff ℝ ∞ (C₁ K) :=
  (M_smooth hK (regular_kH hK)).div (dH_smooth hK) fun _ => (dH_pos hK _).ne'

theorem N_H (hK : 128 ≤ K) (p : Base) :
    p.1*N K H p = α K p*covariance K p-variance K p := by
  let ψ := solve K coord
  have hψ : Regular ψ := regular_solve hK regular_coord
  have hh := ibp hK hψ p
  have hm : E K (voltage ψ) p = -variance K p := by
    unfold ψ
    rw [solve_deriv hK regular_coord]
    exact M_coord hK p
  rw [hm] at hh
  have hn : -E K (fun y => coord y*ψ y) p = covariance K p := N_coord hK p
  have he : E K (fun y => p.1 * (ψ y * center K H y)) p =
      E K (fun y => A K y*ψ y + α K p*(coord y*ψ y)) p := by
    apply E_congr
    intro u
    rw [A_eq hK]
    dsimp only
    ring
  rw [E_mul,test_center hK hψ regular_H (solve_zero hK regular_coord),
    E_add hK ((regular_A hK).mul hψ) ((constant _).mul (regular_coord.mul hψ)),E_mul] at he
  rw [N_eq hK regular_H,← hn]
  change p.1 * -E K (fun y => ψ y*H y) p = _
  linarith

theorem velocity_ratio (hK : 128 ≤ K) (p : Base) :
    1-p.1^2*A₁ K p = covariance K p/variance K p^2 := by
  have hh := (solve_zero hK regular_H).score hK (regular_solve hK regular_H) p
  rw [solve_deriv hK regular_H] at hh
  have he : p.1^2 * E K (shiftDir (solve K H)) p =
      p.1*M K H p + stiffness K p*(p.1*N K H p) := by
    rw [sq,mul_assoc,hh,M,N]
    ring
  rw [N_H hK] at he
  have hu : dH K p + p.1^2 * E K (shiftDir (solve K H)) p =
      stiffness K p * α K p * covariance K p := by
    rw [he,dH]
    linarith [stiffness_identity hK p]
  have hd := dH_pos hK p
  have hv := variance_pos hK p
  rw [A₁,eq_div_iff (by positivity : variance K p ^ 2 ≠ 0)]
  apply mul_right_cancel₀ hd.ne'
  calc
    _ = (dH K p+p.1^2*E K (shiftDir (solve K H)) p)*variance K p^2 := by
      field_simp
      ring
    _ = _ := by
      rw [hu,dH_eq hK]
      linear_combination (α K p*covariance K p*variance K p) * stiffness_identity hK p

theorem velocity_lower (hK : 128 ≤ K) (p : Base) : 1 ≤ 1-p.1^2*A₁ K p := by
  rw [velocity_ratio hK]
  exact (one_le_div (sq_pos_of_pos (variance_pos hK _))).mpr (cov_lower hK _)

theorem C₁_eq (hK : 128 ≤ K) (p : Base) :
    C₁ K p = EvenDescent.right (variance K) p / 2 := by
  rw [C₁,div_eq_div_iff (dH_pos hK p).ne' two_ne_zero,mul_comm,kH_variance hK,mul_comm]

end KineticCanards.Poisson
