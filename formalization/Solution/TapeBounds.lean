module
public import Solution.Tape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform comparison on every segment of a history. -/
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


namespace Compared
variable (H : Compared l P A L ρ R r h d q X Y)
include H

theorem mean : Twin (zone l) (lift d)
    (stateX (slices P ρ r X)) (stateX (slices P ρ r Y)) (fun _ => 1) := by
  apply twin_stage
  intro j
  simp only [place,stateX,readAt,slices,Tape.slice,Slice.input,Path.offset,Tape.path,
    Nat.add_zero,Tape.height,idx_side,Tape.leg_idx]
  exact H.coupled.mean j

theorem velocity : Twin (zone l) (lift d)
    (speed P ρ r X) (speed P ρ r Y) (primary R r) := by
  apply twin_stage
  intro j
  simp only [place,speed,readAt,Tape.speed,primary,idx_side,Tape.leg_idx]
  exact H.coupled.speed j

theorem derivative : Twin (zone l) (lift d)
    (acc P ρ r X) (acc P ρ r Y) (secondary L R r) := by
  apply twin_stage
  intro j
  simp only [place,acc,readAt,Tape.acc,secondary,idx_side,Tape.leg_idx]
  exact H.coupled.acceleration j

theorem times : Relative (zone l) (lift d)
    (Response.clock (slices P ρ r X)) (Response.clock (slices P ρ r Y)) (nominal R r) := by
  have hh (j : Stage) : Relative (line (rows l)) (axes (row d))
      (fun p => Response.clock (slices P ρ r X) (place j p))
      (fun p => Response.clock (slices P ρ r Y) (place j p))
      (fun p => nominal R r (place j p)) := by
    simp only [place,Response.clock,readAt,slices,Tape.slice,Slice.input,Path.offset,Tape.path,
      Nat.add_zero,Tape.pace,nominal,idx_side,Tape.leg_idx]
    exact H.coupled.clock j
  exact ⟨twin_stage fun j => (hh j).toTwin,by_stage fun j => (hh j).left,by_stage fun j => (hh j).right⟩

theorem amplitude :
    (fun i => (X i).σ-(Y i).σ) =O[l] d :=
  H.change.noise.comp_tendsto (show Tendsto (fun i => (i,(0:ℕ))) l (rows l) from
    across_map tendsto_id (Eventually.of_forall fun _ => trivial))
end Compared
end KineticCanards.Circuit
