module
public import Solution.VarianceFall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An almost conserved quantity through each rising segment. -/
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


def conserved (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  P.invariant (pointAt P ρ r X p) (temp P ρ r X p)
def leak (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  P.W (pointAt P ρ r X p)*(heat P ρ r X p-speed P ρ r X p*trend P ρ r X p)

theorem smooth_invariant (P : Physical K b Rm) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => P.invariant p.1 p.2) :=
  ((P.center_smooth.comp (contDiff_fst.comp contDiff_fst)).add
   ((P.ws.comp contDiff_fst).mul (contDiff_snd.sub
    (P.center_smooth.comp (contDiff_fst.comp contDiff_fst))))).sub
      (P.shift_smooth.comp contDiff_fst)

theorem Admissible.move (H : Admissible l P A L ρ R r h X) :
    Moving l (slices P ρ r X) (zed P ρ r X) (speed P ρ r X) :=
  by
    filter_upwards [H.stages] with i hi
    exact ⟨(X i).glue P ρ (r i),fun m => (hi m).position⟩

theorem Admissible.invariant (H : Admissible l P A L ρ R r h X) :
    Moving l (slices P ρ r X) (conserved P ρ r X) (leak P ρ r X) := by
  filter_upwards [H.move,H.heat] with i h₁ h₂
  refine ⟨fun m => congrArg₂ (fun z t => P.invariant ((X i).σ,z) t) (h₁.1 m) (h₂.1 m),
    fun m => ⟨(smooth_invariant P).continuous.comp_continuousOn
      (((continuousOn_const (c := (X i).σ)).prodMk (h₁.2 m).cont).prodMk (h₂.2 m).cont),
      fun s hs => ?_⟩⟩
  refine (P.derivative ((h₁.2 m).deriv s hs) ((h₂.2 m).deriv s hs) (X i).σ).congr_deriv ?_
  simp only [series,leak,pointAt,trend]
  ring

theorem leak_eq {p : Zone ι} (hp : 0 < r p.1) :
    Response.clock (slices P ρ r X) p*leak P ρ r X p =
      P.W (pointAt P ρ r X p)*(tick (slices P ρ r X) (excess P ρ r X) p-
        Response.clock (slices P ρ r X) p*(r p.1)^2*misses P ρ r X p*trend P ρ r X p) := by
  have he : P.B b (pointAt P ρ r X p)*trend P ρ r X p = rhs P ρ r X p :=
    P.speed_drift _ _
  rw [tick,excess,← he,misses,leak]
  field_simp
  ring

namespace Compared
variable (H : Compared l P A L ρ R r h d q X Y)
include H

theorem leakage (hj : j.rising = true) :
    Twin (line (rows l)) (axes (row d))
      (alongStep j (tick (slices P ρ r X) (leak P ρ r X)))
      (alongStep j (tick (slices P ρ r Y) (leak P ρ r Y)))
      (fluxLine (wall j (row R) (row r))) := by
  have hr : ∀ᶠ p in line (rows l), 0 < r (place j p).1 :=
    ((initial l).comp (stage_map l j)).eventually H.left.zoom.rp
  have hs := (H.cost.comp (stage_map l j)).trans (wall_major H.coupled.first.zoom j)
  have ht := (H.delay_rise hj).mul_bdd (H.rate.comp (stage_map l j))
  exact (((H.point.smooth P.ws).comp (stage_map l j)).times (hs.sub ht)).congr
    (hr.mono fun _ h => (leak_eq h).symm) (hr.mono fun _ h => (leak_eq h).symm)

theorem temp_up (hj : j.rising = true) :
    Twin (rows l) (row d) (delta j (conserved P ρ r X)) (delta j (conserved P ρ r Y))
      (fun i => row R i*row r i) :=
  (wall_envelope H.coupled.first.zoom j).twin H.change.nn
    (past_gradient H.left.invariant j) (past_gradient H.right.invariant j) (H.leakage hj)
end Compared
end KineticCanards.Circuit
