module
public import Solution.PassageData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Coefficient comparisons that keep the change of the imposed force separate. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)

variable {K b Rm L A s a : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {X Y : ι → Leg}

def dragLine (R r : ι → ℝ) := Seam.friction (count R r)
def grid (R r : ι → ℝ) (p : ι × ℝ) := mass (count R r p.1) p.2
def stiff (P : Physical K b Rm) (r : ι → ℝ) (X : ι → Leg) (p : ι × ℝ) :=
  (X p.1).stiff P (r p.1) p.2
def refSlope (P : Physical K b Rm) (X : ι → Leg) (p : ι × ℝ) :=
  deriv (fun u => (X p.1).ref P u^2) p.2

namespace Common
variable (H : Common l P L R r h d X Y)
include H

theorem target : Twin (line l) (axes d) (atLine X (Leg.ref P)) (atLine Y (Leg.ref P))
    (fun _ => 1) := H.pos.smooth (P.b_smooth b)

theorem away_target : (fun _ => (1:ℝ)) =O[line l] (atLine X (Leg.ref P)) ∧
    (fun _ => (1:ℝ)) =O[line l] (atLine Y (Leg.ref P)) :=
  H.pos.smooth_away (P.b_smooth b).continuous (P.b_pos b)

theorem lin : Twin (line l) (axes d) (atLine X (fun x => x.linear b))
    (atLine Y (fun y => y.linear b)) (axes R) :=
  (((H.angle.const_mul 2).times H.endpoint).mul_const b).comp (line_fst l)

theorem factor : Twin (line l) (axes d) (atLine X (fun x _ => -2*x.s*x.E))
    (atLine Y (fun y _ => -2*y.s*y.E)) (axes R) :=
  ((H.angle.const_mul (-2)).times H.endpoint).comp (line_fst l)

theorem force : Twin (line l) (axes d) (atLine X (fun x _ => -2*x.s*x.E*x.bias))
    (atLine Y (fun y _ => -2*y.s*y.E*y.bias)) (axes R) :=
  H.factor.mul_bdd (H.bias.comp (line_fst l))

theorem slope : Twin (line l) (axes d) (refSlope P X) (refSlope P Y) (axes R) := by
  have ht := (H.angle.neg.comp (line_fst l)).times (((H.endpoint.const_mul 2).comp
    (line_fst l)).mul_bdd H.target |>.mul_bdd (H.pos.smooth (right_smooth (P.b_smooth b))))
  exact ht.congr (Eventually.of_forall fun p => ((X p.1).deriv_sq P p.2).deriv.symm)
    (Eventually.of_forall fun p => ((Y p.1).deriv_sq P p.2).deriv.symm)

theorem stiff_scale : Twin (line l) (axes d) (stiff P r X) (stiff P r Y) (dragLine R r) := by
  have he := ((H.relative.pow 2).rhs (z := fun _ => 1) (by simp)).const_mul 2
  have hh := ((he.comp (line_fst l)).times (H.pos.smooth P.a_smooth)).times (Twin.self (dragLine R r))
  exact hh.congr (((line_fst l).eventually H.first).mono fun p hp => (hp.stiff_eq p.2).symm)
    (((line_fst l).eventually H.second).mono fun p hp => (hp.stiff_eq p.2).symm)

theorem stiff_order : Twin (line l) (axes d) (stiff P r X) (stiff P r Y) (axes (count R r)) := by
  refine H.stiff_scale.trans (IsBigO.by_pos (across_iff.mpr ?_))
  filter_upwards [H.zoom.np] with i hi
  exact fun t ht => ⟨mul_nonneg hi.le (sub_nonneg.mpr ht.2),
    mul_le_of_le_one_right hi.le (by linarith [ht.1])⟩

theorem pos_drag : ∀ᶠ p in line l, 0 ≤ dragLine R r p := by
  exact across_iff.mpr (H.zoom.np.mono fun _ hi _ ht => mul_nonneg hi.le (sub_nonneg.mpr ht.2))

theorem input_change {I W : ι × ℝ → ℝ}
    (hx : atLine X Leg.J =O[line l] fun p => h p.1*I p)
    (hv : (fun p => atLine X Leg.J p-atLine Y Leg.J p) =O[line l] fun p => I p*q p.1)
    (hb : (fun p => R p.1*d p.1) =O[line l] W)
    (hc : (fun p => R p.1*d p.1*(h p.1*I p)) =O[line l] W)
    (ha : (fun p => R p.1*(I p*q p.1)) =O[line l] W) :
    (fun p => atLine X Leg.drive p-atLine Y Leg.drive p) =O[line l] W := by
  refine (((H.force.diff.trans hb).add ((H.factor.diff.mul hx).trans hc)).add
    ((H.factor.snd.mul hv).trans ha)).congr ?_ (fun _ => rfl)
  intro p
  unfold atLine Leg.drive
  ring

end Common
end KineticCanards.Passage
