module
public import Solution.VarianceTrack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The change in recovery variance on the descent, including both paths. -/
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


def buffer (j : Stage) (R r : ι → ℝ) (i : ι) (s : ℝ) := slow j R r i s+R i*r i

theorem buffer_envelope (S : Zoom l R r h) (hj : j.rising = false) :
    Envelope l (buffer j R r) (fun i => R i*r i) := by
  have ht := fall_envelope S hj
  have hs : Envelope l (slow j R r) (fun i => R i*r i) :=
    ⟨ht.cont,ht.nn,ht.size.trans ((isBigO_refl ..).mul (loss_order S))⟩
  refine hs.add (N := fun i _ => R i*r i) ⟨Eventually.of_forall fun _ => continuousOn_const,
    (S.pos.and S.rp).mono fun _ h _ _ => (mul_pos h.1 h.2).le,?_⟩
  simp only [total.const]
  exact isBigO_refl ..

theorem buffer_major (S : Zoom l R r h) (j : Stage) :
    fluxLine (slow j R r) =O[line l] fluxLine (buffer j R r) ∧
    (fun p => R p.1*r p.1) =O[line l] fluxLine (buffer j R r) := by
  have hh : ∀ᶠ p in line l, 0 ≤ slow j R r p.1 p.2 ∧ 0 ≤ R p.1*r p.1 := by
    filter_upwards [(line_fst l).eventually S.pos,(line_fst l).eventually S.rp,
      (line_fst l).eventually S.np,line_mem l] with p hr ht hn hs
    exact ⟨div_nonneg (by positivity) (divisor_pos _ hn hs).le,(mul_pos hr ht).le⟩
  exact ⟨IsBigO.by_pos (hh.mono fun _ h => ⟨h.1,le_add_of_nonneg_right h.2⟩),
    IsBigO.by_pos (hh.mono fun _ h => ⟨h.2,le_add_of_nonneg_left h.1⟩)⟩

namespace Compared
variable (H : Compared l P A L ρ R r h d q X Y)
include H

theorem variance_clock (j : Stage) :
    Twin (line (rows l)) (axes (row d))
      (alongStep j (tick (slices P ρ r X) (heat P ρ r X)))
      (alongStep j (tick (slices P ρ r Y) (heat P ρ r Y)))
      (fluxLine (buffer j (row R) (row r))) := by
  have hu := buffer_major H.coupled.first.zoom j
  have hs := ((H.slow j).mul_bdd (H.drift.comp (stage_map l j))).trans hu.1
  have ht := (H.cost.comp (stage_map l j)).trans hu.2
  refine (ht.add hs).congr (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_) <;>
    simp only [alongStep,fluxLine,atStep,place,tick,excess] <;> ring

theorem temp_down : Twin (rows l) (row d) (descent (temp P ρ r X)) (descent (temp P ρ r Y))
    (fun i => row R i*row r i) := by
  apply past_down H.left.heat H.right.heat
  intro j hj
  exact (buffer_envelope H.coupled.first.zoom hj).twin H.change.nn
    (past_gradient H.left.heat j) (past_gradient H.right.heat j) (H.variance_clock j)
end Compared
end KineticCanards.Circuit
