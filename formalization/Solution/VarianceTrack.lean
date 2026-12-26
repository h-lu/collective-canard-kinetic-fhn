module
public import Solution.ClockWall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Transporting the variance equation and its error to the time of a given segment. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Circuit
open Variance Speed Passage Passage.Stage Response
open EvenDescent (right right_smooth right_deriv)


variable {K b Rm L A ρ s t : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {j : Stage} {n : ℕ}

variable {X Y : ι → Tape}


def temp (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) :=
  Response.mass K b (slices P ρ r X) 2
def heat (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) :=
  dotMass K b (slices P ρ r X) 2
def trend (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  P.Γ (pointAt P ρ r X p)*(P.θ (pointAt P ρ r X p)-temp P ρ r X p)
def rhs (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  P.drift (pointAt P ρ r X p) (temp P ρ r X p)
def excess (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  heat P ρ r X p-r p.1^2*rhs P ρ r X p

theorem Admissible.heat (H : Admissible l P A L ρ R r h X) :
    Moving l (slices P ρ r X) (temp P ρ r X) (Circuit.heat P ρ r X) :=
  H.good.mass_derivative 2

theorem Admissible.excess_eq (H : Admissible l P A L ρ R r h X) :
    varianceError K b (slices P ρ r X) =ᶠ[zone l] excess P ρ r X := by
  filter_upwards [(H.sigma_limit.comp (initial l)).eventually P.scalar_coefficients,H.inside]
    with p hp hi
  have hg := (hp _ hi).1
  simp only [Function.comp_apply] at hg
  unfold excess rhs pointAt Problem.drift
  rw [hg,P.correlation]
  rfl

namespace Compared
variable (H : Compared l P A L ρ R r h d q X Y)
include H

theorem temperature : Twin (zone l) (lift d) (temp P ρ r X) (temp P ρ r Y) (fun _ => 1) :=
  H.parallel.mass _

theorem rate : Twin (zone l) (lift d) (trend P ρ r X) (trend P ρ r Y) (fun _ => 1) :=
  (H.point.smooth P.gamma_smooth).times ((H.point.smooth P.θ_smooth).sub H.temperature)

theorem drift : Twin (zone l) (lift d) (rhs P ρ r X) (rhs P ρ r Y) (fun _ => 1) :=
  ((H.point.smooth P.cs).sub (((Twin.const b).add
    (H.point.smooth P.g_smooth)).times H.temperature)).const_mul 2

theorem residual : Twin (zone l) (lift d) (excess P ρ r X) (excess P ρ r Y)
    (fun p => r p.1*(primary R r p*(r p.1+primary R r p))) :=
  H.accelerating.variance_expansion.congr H.left.excess_eq H.right.excess_eq

theorem cost : Twin (zone l) (lift d)
    (tick (slices P ρ r X) (excess P ρ r X)) (tick (slices P ρ r Y) (excess P ρ r Y))
    (fun p => R p.1*r p.1) := by
  have hu : (fun p => r p.1+primary R r p) =O[zone l] fun _ => (1:ℝ) :=
    (H.left.zoom.rb.comp_tendsto (initial l)).add H.left.size
  refine (H.times.toTwin.mul H.residual).trans
    (((H.left.nominal_load.mul (isBigO_refl (lift r) _)).right_order hu).congr' ?_ .rfl)
  exact Eventually.of_forall fun p => by simp only [Response.lift]; ring
end Compared
end KineticCanards.Circuit
