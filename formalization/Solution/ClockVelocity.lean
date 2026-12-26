module
public import Solution.ClockComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two physical derivatives and the voltage at corresponding clock coordinates. -/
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

variable {ρ : ℝ}

open Stage
variable {Z W : ι → Datum} {x y : ι → Trial}


def w₁ (j : Stage) (R r : ι → ℝ) (p : ι × ℝ) := j.weight₁ (R p.1) (r p.1) p.2
def w₂ (j : Stage) (L : ℝ) (R r : ι → ℝ) (p : ι × ℝ) := j.weight₂ L (R p.1) (r p.1) p.2

def rate (P : Physical K b Rm) (j : Stage) (r : ι → ℝ) (X : ι → Leg) (p : ι × ℝ) :=
  (X p.1).rate P j (r p.1) p.2
def changeRate (P : Physical K b Rm) (j : Stage) (r : ι → ℝ) (X : ι → Leg) (p : ι × ℝ) :=
  (X p.1).change P j (r p.1) p.2

def accLine (P : Physical K b Rm) (j : Stage) (r : ι → ℝ) (X : ι → Leg) (p : ι × ℝ) :=
  (X p.1).acc P j (r p.1) p.2

namespace Coupled
variable (H : Coupled l P A L ρ R r h d q Z W x y)
include H

theorem position (j : Stage) :
    Twin (line l) (axes d) (atLine (legs P Z x j) (fun X => X.height j))
      (atLine (legs P W y j) (fun X => X.height j)) (axes R) :=
  (H.common j).z_rel.comp (line_coord j l)

theorem mean (j : Stage) :
    Twin (line l) (axes d) (atLine (legs P Z x j) (fun X s => P.xf X.σ+X.height j s))
      (atLine (legs P W y j) (fun X s => P.xf X.σ+X.height j s)) (fun _ => 1) :=
  ((H.σ.smooth P.smooth_xf).comp (line_fst l)).add ((H.position j).trans
    (H.first.zoom.bounded.comp_tendsto (line_fst l)))

theorem speed (j : Stage) :
    Twin (line l) (axes d) (rate P j r (legs P Z x j)) (rate P j r (legs P W y j)) (w₁ j R r) := by
  have he : modelLine j R r =O[line l] fun p => j.size₁ (count R r p.1) p.2 := by
    refine IsBigO.by_le (C := 2) two_pos.le (across_iff.mpr ?_)
    filter_upwards [H.first.zoom.np] with i hi
    intro t ht
    change |model j (count R r i) t| ≤ 2*j.size₁ (count R r i) t
    unfold model size₁
    split
    · rw [abs_of_nonneg (show 0 ≤ Rise.size _ _ from sqrt_nonneg _)]
      exact (sqrt_le_one.mpr (min_le_left _ _)).trans (by norm_num)
    have hn := mul_nonneg hi.le ht.1
    rw [Speed.weight,mass,abs_of_nonneg (by positivity)]
    nlinarith [sq_sqrt hn]
  have hv := ((H.velocity j).1.trans he).comp (line_coord j l)
  exact ((Twin.self (fun p : ι × ℝ => (r p.1)^2)).const_mul j.pm).mul hv

theorem load (j : Stage) :
    Twin (line l) (axes d) (accLine P j r (legs P Z x j)) (accLine P j r (legs P W y j))
      (fun p => R p.1 * j.load L (R p.1) (count R r p.1) p.2) := by
  unfold accLine Leg.acc Leg.mult Leg.velocity Leg.sqVelocity Stage.load
  cases he : j.rising
  · have hd := H.falling he
    simpa only [Bool.false_eq_true,↓reduceIte] using!
      (hd.acceleration H.force H.order).rhs (EventuallyEq.symm hd.weight_eq)
  have hu := H.rising he
  simpa only [↓reduceIte] using! (hu.acceleration H.order).rhs (EventuallyEq.symm hu.pulse_eq)

theorem acceleration (j : Stage) :
    Twin (line l) (axes d) (changeRate P j r (legs P Z x j)) (changeRate P j r (legs P W y j))
      (w₂ j L R r) := by
  have ha := H.common j
  have hv := ha.angle.neg.times (Twin.self (fun i => r i^4))
  have he := hv.div (ha.endpoint.const_mul 2)
    (ha.scale₁.const_mul_right (show (2:ℝ) ≠ 0 by norm_num))
    (ha.scale₂.const_mul_right (show (2:ℝ) ≠ 0 by norm_num))
    (ha.zoom.pos.mono fun _ h => h.ne')
  have ht := (H.load j).comp (line_coord j l)
  have hc := (he.comp (line_fst l)).mul ht
  apply hc.trans
  apply IsBigO.by_abs
  apply across_iff.mpr
  filter_upwards [ha.first] with i hi
  intro s hs
  have ht := j.coord_mem hs
  have hu := j.load_bounds hi.scales hi.radius ht
  change |(r i)^4/R i*(R i*j.load L (R i) (count R r i) (j.coord s))| ≤
    (r i)^4 * j.size₂ L (R i) (count R r i) (j.coord s)
  rw [← mul_assoc,div_mul_cancel₀ _ hi.pos.ne',count,abs_of_nonneg (mul_nonneg (show 0 ≤ r i ^ 4 by positivity)
    (zero_le_one.trans hu.1))]
  exact mul_le_mul_of_nonneg_left hu.2.1 (by positivity)

end Coupled
end KineticCanards.Passage
