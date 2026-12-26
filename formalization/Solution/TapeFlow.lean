module
public import Solution.TapeBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Continuity of positions and velocities at both crossings and both turns. -/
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


theorem Tape.glue (X : Tape) (P : Physical K b Rm) (ρ r : ℝ) : glued (X.height P ρ r) := by
  apply glued_iff.mpr
  intro n
  simp [height,Leg.height,Leg.z,Stage.coord,Stage.root,Datum.stage,Datum.leg,
    Datum.endpt,sign,Tape.block]

theorem Leg_zero {Z : Leg} {r R h : ℝ} (H : Z.Piece P j r L R h) :
    Z.velocity P j r 0 = 0 := by
  rw [Leg.velocity,Speed.speed,H.turn.zero,sqrt_zero]

namespace Admissible
variable (H : Admissible l P A L ρ R r h X)
include H

theorem stages : ∀ᶠ i in l, ∀ m,
    ((X i).leg P ρ (r i) m).Piece P (side m) (r i) L (R i) (h i) := by
  have hh : ∀ᶠ i in l, ∀ j, ∀ n, ((X i).block n |>.stage P ρ (r i) j).Piece P j
      (r i) L (R i) (h i) :=
    eventually_all.mpr fun j => rows_iff.mp (H.solved.valid.piece j)
  exact hh.mono fun _ hi m => hi _ _

theorem speed_glued : ∀ᶠ i in l, glued ((X i).speed P ρ (r i)) := by
  filter_upwards [H.stages,rows_iff.mp H.solved.up_match,rows_iff.mp H.solved.down_match]
    with i hs hu hd
  have hz (j : Stage) (n : ℕ) : ((X i).block n |>.stage P ρ (r i) j).velocity P j (r i) 0 = 0 := by
    simpa only [Tape.leg_idx,idx_side] using Leg_zero (hs (idx j n))
  apply glued_iff.mpr
  intro n
  have h₁ : ((X i).block n |>.stage P ρ (r i) uR).velocity P uR (r i) 1 =
      ((X i).block n |>.stage P ρ (r i) uL).velocity P uL (r i) 1 := hu n
  have h₂ : ((X i).block n |>.stage P ρ (r i) dR).velocity P dR (r i) 1 =
      ((X i).block n |>.stage P ρ (r i) dL).velocity P dL (r i) 1 := hd n
  simp [Tape.speed,Leg.rate,Stage.coord,Stage.root,Stage.pm,Stage.rising,hz,h₁,h₂]

theorem travel :
    Moving l (slices P ρ r X) (stateX (slices P ρ r X)) (speed P ρ r X) := by
  filter_upwards [H.stages] with i hs
  refine ⟨fun m => congrArg (P.xf (X i).σ + ·) ((X i).glue P ρ (r i) m),fun m =>
    ⟨(continuousOn_const (c := P.xf (X i).σ)).add (hs m).position.cont,fun t ht => ?_⟩⟩
  exact ((hs m).position.deriv t ht).const_add (P.xf (X i).σ)

theorem acceleration :
    Moving l (slices P ρ r X) (speed P ρ r X) (acc P ρ r X) := by
  filter_upwards [H.stages,H.speed_glued] with i hs hg
  exact ⟨hg,fun m => (hs m).acceleration⟩
end Admissible
end KineticCanards.Circuit
