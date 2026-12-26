module
public import Solution.LagFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The centering improvement in the zeroth and second moment equations. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Tests
variable {X Y : ι → Slice} {φ ψ : ι → ℝ → ℝ} {f g : ℝ → ℝ}
variable {A B C : ι → Action} {d e w z : ι → ℝ}

variable {M N P Q : Zone ι → Action} {W : Zone ι → ℝ} {p : Zone ι}

variable {v₀ v₁ W₀ : Zone ι → ℝ} {R : ι → ℝ}


namespace Parallel
variable (H : Parallel l K b X Y d v₀ v₁ W R)
include H

theorem wide_nu :
    Similar (zone l) (lift d) (Response.mix K b X 1) (Response.mix K b Y 1) (Response.wide X W) :=
  (H.wide_hierarchy 1).1.congr (H.close.fst.eta_one.mono fun _ h f _ => h f)
    (H.close.snd.eta_one.mono fun _ h f _ => h f)

theorem loop :
    LoopPair l K b X Y d (Response.eta K b X 0) (dotEta K b X v₀ 0)
      (Response.eta K b Y 0) (dotEta K b Y v₁ 0) (lag K b X) (lag K b Y) W :=
  H.close.lag_loop H.left.travel H.right.travel H.left.weighted H.right.weighted H.speed
    ((H.wide_nu.left H.close.radii).trans H.left.budget)

theorem drift : Twin (zone l) (lift d) (lagForce K b X) (lagForce K b Y) W :=
  H.close.amplitudes.times H.loop.estimate

theorem dot_two : Twin (zone l) (lift d) (dotMass K b X 2) (dotMass K b Y 2) W := by
  have ht := (((H.close.radii.const_mul (↑(2:ℕ):ℝ)).mul
    (H.wide_nu.eval Nice.coord)).trans H.left.budget)
  exact (ht.sub (((H.eps.const_mul (↑(2:ℕ):ℝ)).mul_const b).mul_bdd (H.mass 2))).congr
    ((H.close.fst.dot_mass 2).mono fun _ h => h.symm) ((H.close.snd.dot_mass 2).mono fun _ h => h.symm)

theorem dot_gamma :
    Similar (zone l) (lift d) (dotMix K b X 0) (dotMix K b Y 0) W := by
  have hh := H.loop.bounds.2.add (H.close.reference₁.mul H.speed)
  refine hh.congr ?_ ?_
  · filter_upwards [H.close.fst.dot_mass 0] with p hp
    intro f hf
    rw [dotEta,hp,mass_zero]; simp
  filter_upwards [H.close.snd.dot_mass 0] with p hp
  intro f hf
  rw [dotEta,hp,mass_zero]; simp
end Parallel
end KineticCanards.Response
