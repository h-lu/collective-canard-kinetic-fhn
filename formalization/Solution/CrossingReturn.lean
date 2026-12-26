module
public import Solution.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The variance return defect is of order rR and varies by at most that order times input distance. -/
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


def discrepancy (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (i : ι × ℕ) :=
  crossing P ρ r X i-P.q (peakPoint X i)*crossing P ρ r X (prior i)-
    (1-P.q (peakPoint X i))*P.τ (peakPoint X i)
def jump (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (i : ι × ℕ) :=
  P.invariant ((X i.1).σ,-bottom P ρ r X i) (trough P ρ r X i)-
    P.invariant ((X i.1).σ,-ideal P X i) (crest P ρ r X i)

theorem Admissible.balance (H : Admissible l P A L ρ R r h X) :
    (fun i => delta uL (conserved P ρ r X) i+jump P ρ r X i+
      P.q (peakPoint X i)*delta uR (conserved P ρ r X) (prior i)) =ᶠ[rows l]
      discrepancy P ρ r X := by
  filter_upwards [H.delta_left,H.delta_right] with i hl hr
  rw [hl,hr,jump,discrepancy]
  have he := P.affine (σ := (X i.1).σ) (z := previous X i) (ideal_iff P X i) (crest P ρ r X i)
  rw [he]
  unfold peakPoint
  ring

namespace Aligned
variable (H : Aligned l P A L ρ R r h d X Y)
include H

theorem jump_order : Twin (rows l) (row d) (jump P ρ r X) (jump P ρ r Y)
    (fun i => row R i*row r i) := by
  have hb : Twin (rows l) (row d) (bottom P ρ r X) (bottom P ρ r Y) (fun _ => 1) :=
    H.coupled.trough.trans H.coupled.first.zoom.bounded
  have hc : Twin (rows l) (row d) (crest P ρ r X) (crest P ρ r Y) (fun _ => 1) :=
    H.temperature.comp (atStep_map l dR (show (0:ℝ) ∈ seg by simp))
  have hu := H.temp_down.mul_bdd ((H.coupled.σ.pair hb.neg).smooth P.ws)
  have hf : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => P.invariant (p.1.1,-p.2) p.1.2) :=
    (smooth_invariant P).comp (((contDiff_fst.comp contDiff_fst).prodMk
      contDiff_snd.neg).prodMk (contDiff_snd.comp contDiff_fst))
  have hv : (fun i => row R i*row r i) =O[rows l] fun _ => (1:ℝ) :=
    H.coupled.first.zoom.bounded.right_order H.coupled.first.zoom.rb
  have ha := increment_at hf (H.coupled.σ.pair hc)
    ((hb.sub (H.left_small.trans hv)).congr
      (Eventually.of_forall fun i => sub_sub_cancel _ _) (Eventually.of_forall fun i => sub_sub_cancel _ _))
    H.left_small hv
  refine (hu.add ha).congr (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ?_) <;>
    simp only [jump,Problem.invariant,descent,crest,trough,blocks,Tape.block] <;> ring

theorem variance : Twin (rows l) (row d) (discrepancy P ρ r X) (discrepancy P ρ r Y)
    (fun i => row R i*row r i) := by
  have ht := (H.upperPoint.smooth P.q_smooth).times
    ((H.temp_up (j := uR) rfl).comp (p := prior) (prior_map l))
  exact (((H.temp_up (j := uL) rfl).add H.jump_order).add ht).congr
    H.left.balance H.right.balance
end Aligned
end KineticCanards.Circuit
