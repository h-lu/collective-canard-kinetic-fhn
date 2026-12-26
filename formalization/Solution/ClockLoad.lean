module
public import Solution.ClockWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform logarithmic derivative bounds before changing the clock. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)
variable {K b Rm σ R L N r A s t e h : ℝ}
variable {P : Physical K b Rm}

open Stage
variable {X : Leg} {j : Stage}


theorem span_mul (hr : 0 < r) (R : ℝ) : span r R*r^2 = R^2 := by
  unfold span
  field_simp

theorem span_root (hr : 0 < r) (hR : 0 < R) (_ht : 0 ≤ t) :
    √(span r R*t) = R/r*√t := by rw [span,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]

namespace Leg
theorem Down.growth (H : X.Down P L R r h) (ht : t ∈ seg) :
    span r R * (r^2*X.down P r t) ≤ 30*X.E*mass (span r R) t := by
  have hr := H.rp
  have hp := H.pos
  have he := H.ep
  have hn := H.np
  have hu := (H.equation.speed_bounds H.solution ht).2
  have h₁ : mass (span r R) t ≥ 2*(R/r*√t) := by
    have hx := sq_nonneg (√(span r R*t)-1)
    rw [sub_sq,sq_sqrt (mul_nonneg hn.le ht.1),span_root hr hp ht.1] at hx
    unfold mass
    linarith
  have h₂ : R^2*√(X.n r*t) ≤ X.E*mass (span r R) t := by
    rw [n,span_root hr he ht.1,show R^2*(X.E/r*√t) = X.E*(R*(R/r*√t)) by ring]
    gcongr
    exact (mul_le_mul_of_nonneg_right H.radius (by positivity)).trans h₁
  have h₃ : R^2*(X.n r*t) ≤ 2*X.E*mass (span r R) t := by
    rw [show R^2*(X.n r*t) = X.E*X.E*(span r R*t) by unfold n span; ring]
    apply mul_le_mul (mul_le_mul_of_nonneg_right H.endpoint he.le)
      (le_add_of_nonneg_left zero_le_one) (mul_nonneg hn.le ht.1) (by positivity)
  rw [← mul_assoc,span_mul hr]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans ?_
  unfold Speed.weight
  linarith only [h₂,h₃]

theorem Up.loss (H : X.Up P L R r h) (ht : t ∈ seg) :
    |Speed.loss (relax L) (span r R) t| *(r^2*X.up P r t) ≤
      30*X.E*layer (relax L) (span r R) t := by
  have hu := H.equation.speed_range H.solution ht
  have hf := H.tame.window.loss_lower ht
  have hn := H.np
  have hp := H.pos
  have he := H.ep
  have hl := H.lp
  have hk := H.scales.rate
  have ht' := ht.1
  have hw := (H.scales.layer_bounds ht).1
  have ha : Speed.loss (relax L) (span r R) t ≤ 0 := by unfold Speed.loss; exact neg_nonpos.mpr (by positivity)
  rw [abs_of_nonpos ha]
  have hb := H.le
  have hc : R^2 ≤ 2*(L*X.E) := by nlinarith [H.radius]
  refine (mul_le_mul (neg_le_neg hf) (mul_le_mul_of_nonneg_left hu.2 (sq_nonneg r))
    (mul_nonneg (sq_nonneg _) hu.1) ((neg_nonneg.mpr ha).trans (neg_le_neg hf))).trans ?_
  rw [show _ = (3*R^2/(96*L))*layer (relax L) (span r R) t from
    (show -(-(strength L/8)*(span r R*layer (relax L) (span r R) t))*(r^2*(3*L)) =
      (3*R^2/(96*L))*layer (relax L) (span r R) t by
        have hr := H.rp
        unfold strength span
        field_simp
        ring)]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Leg
end KineticCanards.Passage
