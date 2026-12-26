module
public import Solution.MeanIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two-path estimates for the mean coordinates and the slow displacement. -/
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


theorem root_radius (S : Zoom l R r h) : r =O[l] R := by
  apply IsBigO.by_pos
  filter_upwards [S.rp,S.long.eventually (eventually_ge_atTop 1),S.scale] with i hi hh he
  exact ⟨hi.le,(le_mul_of_one_le_right hi.le (Real.one_le_sqrt.mpr hh)).trans_eq he⟩

theorem Admissible.weight_small (H : Admissible l P A L ρ R r h X) :
    primary R r =O[zone l] fun p => R p.1^2 :=
  (IsBigO.by_pos (H.heights.mono fun _ h => ⟨(sq_nonneg _).trans h.1,h.2.1⟩)).trans
    ((((root_radius H.zoom).pow 2).add (isBigO_refl ..)).comp_tendsto (initial l))

namespace Compared
variable (H : Compared l P A L ρ R r h d q X Y)
include H

theorem pos : Twin (zone l) (lift d) (zed P ρ r X) (zed P ρ r Y) (lift R) := by
  apply twin_stage
  intro j
  simp only [zed,readAt,place,Tape.height,Tape.leg_idx,idx_side]
  exact H.coupled.position j

theorem noise : Twin l d (fun i => (X i).σ) (fun i => (Y i).σ) (fun _ => 1) :=
  Twin.one (H.left.sigma_bound.trans H.left.zoom.hb)
    (H.right.sigma_bound.trans H.right.zoom.hb) H.amplitude

theorem point : Twin (zone l) (lift d) (pointAt P ρ r X) (pointAt P ρ r Y) (fun _ => 1) :=
  (H.noise.comp (initial l)).pair (H.pos.trans (H.left.zoom.bounded.comp_tendsto (initial l)))

theorem chart : Twin (zone l) (lift d)
    (fun p => P.F (pointAt P ρ r X p)) (fun p => P.F (pointAt P ρ r Y p)) (lift R) :=
  (H.pos.mul_bdd (H.point.smooth P.vs)).congr (Eventually.of_forall fun _ => P.v_eq _ _)
    (Eventually.of_forall fun _ => P.v_eq _ _)

theorem bias : Twin (rows l) (row d) (offset P ρ r X) (offset P ρ r Y) (fun _ => 1) :=
  (H.coupled.common uR).bias

theorem y : Twin (zone l) (lift d) (relativeY P ρ r X) (relativeY P ρ r Y)
    (fun p => R p.1^2) := by
  have hs := (H.noise.comp (initial l)).pow 2
  simp only [one_pow] at hs
  exact ((H.chart.pow 2).add ((hs.times H.accelerating.lag_bounds.1).trans
    H.left.weight_small)).sub (H.velocity.trans H.left.weight_small)

theorem dotY : Twin (zone l) (lift d) (changeY P ρ r X) (changeY P ρ r Y)
    (fun p => r p.1^2*R p.1) := by
  have hu : (fun p : Zone ι => R p.1^2) =O[zone l] lift R := by
    simp only [sq]
    exact (isBigO_refl ..).right_order (H.left.zoom.bounded.comp_tendsto (initial l))
  have hr : (fun p : Zone ι => r p.1^2) =O[zone l] lift R :=
    (((root_radius H.left.zoom).pow 2).comp_tendsto (initial l)).trans hu
  exact (Twin.self (fun p : Zone ι => r p.1^2)).mul
    ((H.pos.sub ((H.y.trans hu).const_mul b)).sub
    ((Twin.same hr).mul_bdd (H.bias.comp (slot_map l))))
end Compared
end KineticCanards.Circuit
