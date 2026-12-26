module
public import Solution.LapMonotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The peak and trough of the physical mean voltage are the prescribed chart endpoints. -/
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

variable {U V : ι → Peaks} {J I : ι → Drive}

namespace Lap
variable (Z : Lap)
def height (j : Stage) (s : ℝ) := x (Z.μ j s)-Tilt.fold Z.K Z.D
def graph (t : ℝ) := x (Z.cycle.μ t)-Tilt.fold Z.K Z.D

structure Terrain (R W : ℝ) : Prop where
  top : Z.height uR 1 = R
  low : Z.height uL 0 = -W
  pos : 0 < W
  up : ∀ j : Stage, j.rising = true → StrictMonoOn (Z.height j) seg
  down : ∀ j : Stage, j.rising = false → StrictAntiOn (Z.height j) seg

namespace Terrain
variable {Z} {m u : ℝ} (H : Z.Terrain m u) (G : Z.Closed)
include H G

theorem peak : Z.graph Z.peak = m := by rw [graph,G.peak_eq]; exact H.top
theorem trough : Z.graph 0 = -u := by rw [graph,G.spec.1]; exact H.low
theorem osc : Z.cycle.osc = m+u := by
  have h₁ := H.peak G
  have h₂ := H.trough G
  unfold graph at h₁ h₂
  change x (Z.cycle.μ Z.peak)-x (Z.cycle.μ 0) = m+u
  linarith only [h₁,h₂]

theorem increase : StrictMonoOn Z.graph (Icc 0 Z.peak) := by
  apply G.increase
  intro j hj a ha b hb hab
  simp only [Function.comp_apply,graph,G.trace _ ha,G.trace _ hb]
  exact H.up j hj ha hb hab

theorem decrease : StrictAntiOn Z.graph (Icc Z.peak Z.period) := by
  apply G.decrease
  intro j hj a ha b hb hab
  simp only [Function.comp_apply,graph,G.trace _ ha,G.trace _ hb]
  exact H.down j hj ha hb hab

end Terrain
end Lap

theorem Admissible.terrain (H : Admissible l P A L ρ R r h X) :
    ∀ᶠ i in l, ∀ n, ((X i).lap P ρ (r i) n).Terrain ((X i).peak n)
      (bottom P ρ r X (i,n)) := by
  filter_upwards [zone_iff.mp H.means,H.fold,H.stages] with i hm hf hs
  intro n
  let Z := (X i).lap P ρ (r i) n
  have he (j : Stage) (s : ℝ) (ht : s ∈ seg) :
      Z.height j s = ((X i).leg P ρ (r i) (idx j n)).height j s := by
    have hx : x (Z.μ j s) = P.xf (X i).σ + (X i).height P ρ (r i) (idx j n) s :=
      (hm _ _ ht).1
    change x (Z.μ j s)-Tilt.fold K ((X i).σ^2) = _
    rw [hx,hf,add_sub_cancel_left,Tape.height,idx_side]
  have hp (j : Stage) :
      ((X i).leg P ρ (r i) (idx j n)).Piece P j (r i) L (R i) (h i) := by
    have hh := hs (idx j n)
    rw [idx_side] at hh
    exact hh
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [he uR 1 (by simp)]
    simp [Leg.height,Leg.z,Stage.coord,Stage.root,Datum.stage,Datum.leg,
      Datum.endpt,Stage.sign,Tape.block]
  · rw [he uL 0 (by simp)]
    simp [Leg.height,Leg.z,Stage.coord,Stage.root,Datum.stage,Datum.leg,
      Datum.endpt,Stage.sign,Tape.block,bottom,effect,previous,blocks,fitted,row]
  · simpa only [Tape.leg_idx,Datum.stage,Datum.leg,Datum.endpt,bottom,effect,previous,
      blocks,fitted,row,Tape.block] using (hp uL).range.ep
  · intro j hj a ha b hb hab
    rw [he j a ha,he j b hb]
    exact up_height (hp j).range.ep (hp j).angle hj ha hb hab
  intro j hj a ha b hb hab
  rw [he j a ha,he j b hb]
  exact down_height (hp j).range.ep (hp j).angle hj ha hb hab

theorem Given.top_eq (H : Given l P A L ρ R r h U) :
    ∀ᶠ i in l, x ((U i).topLaw P ρ (r i)) =
      (U i).top 0 + Tilt.fold K ((U i).σ^2) := by
  filter_upwards [H.admissible.terrain] with i hi
  exact sub_eq_iff_eq_add.mp (hi 0).top

end KineticCanards.Circuit
