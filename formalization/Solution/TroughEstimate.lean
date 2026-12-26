module
public import Solution.CircuitTurns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The shift in landing height and its effect on the left endpoint, uniformly in the past. -/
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

namespace Aligned
variable (H : Aligned l P A L ρ R r h d X Y)
include H


theorem upperPoint : Twin (rows l) (row d) (peakPoint X) (peakPoint Y) (fun _ => 1) :=
  H.coupled.σ.pair (H.coupled.peak.trans H.coupled.first.zoom.bounded)

theorem upperRise : Twin (rows l) (row d) (peakRise P X) (peakRise P Y)
    (fun i => row R i^2) ∧
    (fun i => row R i^2) =O[rows l] peakRise P X ∧
    (fun i => row R i^2) =O[rows l] peakRise P Y := by
  have hu := H.upperPoint.smooth_away P.vs.continuous (fun p => P.v_pos p.1 p.2)
  have h₁ : (fun i => row R i) =O[rows l] previous X := (H.coupled.common dR).scale₁
  have h₂ : (fun i => row R i) =O[rows l] previous Y := (H.coupled.common dR).scale₂
  have hx : (fun i => previous X i*P.v (peakPoint X i)) =ᶠ[rows l]
      (fun i => P.F (peakPoint X i)) := Eventually.of_forall fun _ => P.v_eq _ _
  have hy : (fun i => previous Y i*P.v (peakPoint Y i)) =ᶠ[rows l]
      (fun i => P.F (peakPoint Y i)) := Eventually.of_forall fun _ => P.v_eq _ _
  refine ⟨((H.coupled.peak.mul_bdd (H.upperPoint.smooth P.vs)).congr hx hy).pow 2,?_,?_⟩
  · exact ((h₁.mul hu.1).congr' (Eventually.of_forall fun _ => mul_one _) hx).pow 2
  exact ((h₂.mul hu.2).congr' (Eventually.of_forall fun _ => mul_one _) hy).pow 2

theorem shift : Twin (rows l) (row d) (effect P ρ r X) (effect P ρ r Y) (row (loss R r)) := by
  have ht : Twin (rows l) (row d) (fun i => peakRise P X i*effect P ρ r X i)
      (fun i => peakRise P Y i*effect P ρ r Y i) (fun i => row R i^2*row (loss R r) i) :=
    (H.drop_y.sub H.fall_correction).congr (H.left.turns.mono fun _ he => by rw [← he]; ring)
      (H.right.turns.mono fun _ he => by rw [← he]; ring)
  obtain ⟨hu,hx,hy⟩ := H.upperRise
  have hn : ∀ᶠ i in rows l, row R i^2 ≠ 0 :=
    H.coupled.first.zoom.pos.mono fun _ h => (sq_pos_of_pos h).ne'
  exact ((ht.div hu hx hy hn).congr
      ((hx.eq_zero_imp.and hn).mono fun _ hi => mul_div_cancel_left₀ _ (mt hi.1 hi.2))
      ((hy.eq_zero_imp.and hn).mono fun _ hi => mul_div_cancel_left₀ _ (mt hi.1 hi.2))).rhs
    (hn.mono fun _ h => mul_div_cancel_left₀ _ h)

theorem left_error : Twin (rows l) (row d)
    (fun i => bottom P ρ r X i-ideal P X i) (fun i => bottom P ρ r Y i-ideal P Y i)
    (fun i => row R i*row (loss R r) i) := by
  have hu := increment_zero (ratio_smooth P) H.upperPoint H.shift
    (((loss_order H.left.zoom).trans H.left.zoom.rb).comp_tendsto (rows_fst l))
  refine (H.coupled.peak.mul hu).congr (Eventually.of_forall fun i => ?_)
    (Eventually.of_forall fun i => ?_) <;>
    simp only [peakPoint,previous,bottom,ideal,mul_sub,ratio_eq,blocks,Tape.block]

theorem left_small : Twin (rows l) (row d)
    (fun i => bottom P ρ r X i-ideal P X i) (fun i => bottom P ρ r Y i-ideal P Y i)
    (fun i => row R i*row r i) :=
  H.left_error.trans ((isBigO_refl ..).mul ((loss_order H.left.zoom).comp_tendsto (rows_fst l)))
end Aligned
end KineticCanards.Circuit
