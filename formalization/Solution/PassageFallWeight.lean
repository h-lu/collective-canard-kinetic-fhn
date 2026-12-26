module
public import Solution.PassageFallPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform equivalence of the falling velocity and acceleration weights. -/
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

def bot (R r : ι → ℝ) (p : ι × ℝ) := Speed.weight (count R r p.1) p.2
def botAt (r : ι → ℝ) (X : ι → Leg) (p : ι × ℝ) := Speed.weight (countAt r X p.1) p.2

theorem by_estimate {f g : ι → ℝ} (h : ∀ᶠ i in l, |f i| ≤ g i) {w : ι → ℝ}
    (hg : g =O[l] w) : f =O[l] w := (IsBigO.by_abs h).trans hg

structure FallWeight (l : Filter ι) (P : Physical K b Rm) (L : ℝ)
    (R r h : ι → ℝ) (X : ι → Leg) : Prop where
  large : 4 ≤ L
  good : ∀ᶠ i in l, Leg.Down P L (R i) (r i) (h i) (X i)

namespace FallWeight
variable (H : FallWeight l P L R r h X)
include H

theorem sizes : ∀ᶠ i in l, countAt r X i ≤ L^2*count R r i := by
  filter_upwards [H.good] with i hi
  unfold count countAt Leg.n span
  rw [← mul_pow,← mul_div_assoc]
  exact pow_le_pow_left₀ (div_nonneg hi.ep.le hi.rp.le)
    (div_le_div_of_nonneg_right (by linarith [hi.ep,hi.hi]) hi.rp.le) _

theorem bot_le : botAt r X =O[line l] bot R r := by
  apply IsBigO.by_le (C := L^2) (sq_nonneg _)
  apply across_iff.mpr
  filter_upwards [H.good,H.sizes] with i hi hs
  intro t ht
  have hv : 0 ≤ botAt r X (i,t) :=
    add_nonneg (mul_nonneg hi.npos.le ht.1) (sqrt_nonneg _)
  rw [abs_of_nonneg hv]
  exact Fall.weight_le hs (by nlinarith [H.large]) hi.np ht.1

theorem cost_le : costAt r X =O[line l] cost R r := by
  have hn : countAt r X =O[l] count R r := IsBigO.by_le (C := L^2) (sq_nonneg _)
    ((H.good.and H.sizes).mono fun _ hi =>
      (abs_of_pos (show 0 < countAt r X _ from hi.1.npos)).trans_le hi.2)
  refine (hn.comp_tendsto (line_fst l)).mul (f₂ := gridAt r X) (g₂ := grid R r)
    (IsBigO.by_le (C := L^2) (sq_nonneg _) (across_iff.mpr ?_))
  filter_upwards [H.good,H.sizes] with i hi hs
  intro t ht
  rw [abs_of_pos (show 0 < gridAt r X (i,t) from mass_pos hi.npos ht.1)]
  change 1+countAt r X i*t ≤ L^2*(1+count R r i*t)
  linarith only [show 1 ≤ L^2 by nlinarith [H.large],mul_le_mul_of_nonneg_right hs ht.1]

theorem bdd : down P r X =O[line l] bot R r := by
  apply by_estimate _ (H.bot_le.const_mul_left 10)
  apply across_iff.mpr
  filter_upwards [H.good] with i hi
  intro t ht
  rw [abs_of_nonneg (show 0 ≤ down P r X (i,t) from sqrt_nonneg _)]
  exact (hi.equation.speed_bounds hi.solution ht).2

theorem away : bot R r =O[line l] down P r X := by
  have hl : 0 < L := by linarith [H.large]
  refine IsBigO.by_le (C := L^2*(8*L)) (by positivity) (across_iff.mpr ?_)
  filter_upwards [H.good] with i hi
  intro t ht
  have hv : 0 ≤ bot R r (i,t) :=
    add_nonneg (mul_nonneg hi.np.le ht.1) (sqrt_nonneg _)
  rw [abs_of_nonneg hv,mul_assoc]
  exact (Fall.weight_le hi.span_lower (by nlinarith [H.large]) hi.npos ht.1).trans
    (mul_le_mul_of_nonneg_left (hi.equation.prod_weight hi.solution ht) (sq_nonneg _))

theorem acc : downAcc P r X =O[line l] cost R r := by
  apply by_estimate _ (H.cost_le.const_mul_left 100)
  apply across_iff.mpr
  filter_upwards [H.good] with i hi
  intro t ht
  exact (hi.equation.acc_bound hi.solution ht).trans_eq (mul_assoc ..)

end FallWeight
end KineticCanards.Passage
