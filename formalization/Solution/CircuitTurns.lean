module
public import Solution.SmoothIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Chart values at the turns and the small lag correction to the descending displacement. -/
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


def previous (X : ι → Tape) (i : ι × ℕ) := (blocks X i).prev
def effect (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (i : ι × ℕ) :=
  (fitted P ρ (row r) (blocks X) i).1
def bottom (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (i : ι × ℕ) :=
  landing P (X i.1).σ (previous X i) (effect P ρ r X i)
def ideal (P : Physical K b Rm) (X : ι → Tape) (i : ι × ℕ) :=
  landing P (X i.1).σ (previous X i) 0
def peakPoint (X : ι → Tape) (i : ι × ℕ) := ((X i.1).σ,previous X i)
def peakRise (P : Physical K b Rm) (X : ι → Tape) (i : ι × ℕ) :=
  P.F (peakPoint X i)^2
def hill (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  P.F (pointAt P ρ r X p)^2

theorem dR_start (i : ι × ℕ) :
    atStep dR (zed P ρ r X) i 0 = previous X i := by
  simp [atStep,zed,readAt,Tape.height,Leg.height,Leg.z,Stage.coord,Stage.root,Datum.stage,
    Datum.leg,Datum.endpt,sign,previous,blocks]

theorem dL_end (i : ι × ℕ) :
    atStep dL (zed P ρ r X) i 1 = -bottom P ρ r X i := by
  simp [atStep,zed,readAt,Tape.height,Leg.height,Leg.z,Stage.coord,Stage.root,Datum.stage,
    Datum.leg,Datum.endpt,sign,previous,blocks,bottom,effect,fitted,row,Tape.block]

theorem Admissible.turns (H : Admissible l P A L ρ R r h X) :
    descent (hill P ρ r X) =ᶠ[rows l] fun i => peakRise P X i*effect P ρ r X i := by
  filter_upwards [H.solved.valid.trial] with i hi
  change P.F ((X i.1).σ,atStep dL (zed P ρ r X) i 1)^2-
    P.F ((X i.1).σ,atStep dR (zed P ρ r X) i 0)^2 = _
  have hh : |effect P ρ r X i| ≤ 1/2 := hi.1.trans H.room.small
  rw [dL_end,dR_start,bottom,landing_eq P _ _ hh,peakRise,peakPoint]
  ring

theorem atStep_map (l : Filter ι) (j : Stage) (ht : t ∈ seg) :
    Tendsto (fun i : ι × ℕ => (i.1,idx j i.2,t)) (rows l) (zone l) :=
  (stage_map l j).comp (line_at _ ht)

namespace Compared
variable (H : Compared l P A L ρ R r h d q X Y)
include H

theorem turn_gap (ht : t ∈ seg) (hj : j.coord t = 0) :
    Twin (rows l) (row d)
      (fun i => atStep j (relativeY P ρ r X) i t-atStep j (hill P ρ r X) i t)
      (fun i => atStep j (relativeY P ρ r Y) i t-atStep j (hill P ρ r Y) i t)
      (fun i => row r i^2) := by
  have hs := (H.noise.comp (initial l)).pow 2
  simp only [one_pow] at hs
  have hb := ((hs.times H.accelerating.lag_bounds.1).sub H.velocity).comp (atStep_map l j ht)
  refine ((hb.congr (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ?_))).rhs
    (Eventually.of_forall fun i => ?_)
  · unfold atStep relativeY hill; ring
  · unfold atStep relativeY hill; ring
  simp [primary,hj,weight₁,size₁,Speed.mass,row]

theorem fall_correction : Twin (rows l) (row d)
    (fun i => descent (relativeY P ρ r X) i-descent (hill P ρ r X) i)
    (fun i => descent (relativeY P ρ r Y) i-descent (hill P ρ r Y) i)
    (fun i => row R i^2*row (loss R r) i) := by
  have hb := (H.turn_gap (j := dL) (t := 1) (by simp) (by simp [Stage.coord,Stage.root])).sub
    (H.turn_gap (j := dR) (t := 0) (by simp) (by simp [Stage.coord,Stage.root]))
  refine (hb.trans (IsBigO.by_pos (((rows_fst l).eventually (loss_lower H.left.zoom)).mono
    fun _ h => ⟨sq_nonneg _,h⟩))).congr (Eventually.of_forall fun i => ?_)
      (Eventually.of_forall fun i => ?_) <;> unfold descent <;> ring

end Compared
end KineticCanards.Circuit
