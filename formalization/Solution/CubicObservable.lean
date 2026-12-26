module
public import Solution.VarianceSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The scalar voltage lag and its strictly positive feedback denominator. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

def H (y : Point) := -y.1.2*y.2^2-y.1.1/3*y.2^3
def α (K : ℝ) (p : Base) := K-1+p.2^2
def dH (K : ℝ) (p : Base) := 1-p.1*M K H p

theorem regular_H : Regular H :=
  ((regular_param (f := Prod.snd) contDiff_snd).neg.mul (regular_coord.pow 2)).sub
    (((regular_param (f := Prod.fst) contDiff_fst).div_const 3).mul (regular_coord.pow 3))

theorem moment (K : ℝ) (n : ℕ) (p : Base) :
    E K (fun y => coord y^n) p = Tilt.centered K n p / Z K p := by
  rw [E_eq]
  rfl

theorem H_mean (hK : 128 ≤ K) (p : Base) : E K H p = Tilt.correction K p := by
  have hh : E K H p = E K (fun y => -p.2*coord y^2-p.1/3*coord y^3) p :=
    E_congr K (fun _ => rfl)
  rw [hh,E_sub hK ((constant _).mul (regular_coord.pow _))
    ((constant _).mul (regular_coord.pow _)),E_mul,E_mul,moment,moment,Z,Tilt.correction]
  ring

theorem A_eq (hK : 128 ≤ K) (y : Point) :
    A K y = -α K y.1*coord y + y.1.1*center K H y := by
  unfold A α coord center H
  rw [show E K (fun z => -z.1.2*z.2^2-z.1.1/3*z.2^3) y.1 = _ from H_mean hK y.1]
  rw [show Tilt.center K y.1 = -y.1.1*Tilt.correction K y.1 from
    Tilt.center_correction hK y.1.1 y.1.2]
  ring

theorem dH_eq (hK : 128 ≤ K) (p : Base) : dH K p = α K p*variance K p := by
  have he : E K (fun y => A K y*coord y) p =
      E K (fun y => (-α K p)*coord y^2 + p.1*(coord y*center K H y)) p := by
    apply E_congr
    intro u
    rw [A_eq hK]
    dsimp only
    ring
  have hc := regular_center hK regular_H
  rw [E_add hK ((constant _).mul (regular_coord.pow 2))
    ((constant _).mul (regular_coord.mul hc)),E_mul,E_mul,
    test_center hK regular_coord regular_H (coord_vanishes hK)] at he
  have hi := ibp hK regular_coord p
  rw [voltage_coord,const_mean hK,he] at hi
  rw [dH,M_eq hK regular_H,variance]
  linarith

theorem dH_pos (hK : 128 ≤ K) (p : Base) : 0 < dH K p := by
  rw [dH_eq hK]
  exact mul_pos (by unfold α; nlinarith) (variance_pos hK p)

theorem dH_smooth (hK : 128 ≤ K) : ContDiff ℝ ∞ (dH K) :=
  contDiff_const.sub (contDiff_fst.mul (M_smooth hK regular_H))

theorem dH_zero (K x : ℝ) : dH K (0,x) = 1 := by simp [dH]

end KineticCanards.Poisson
