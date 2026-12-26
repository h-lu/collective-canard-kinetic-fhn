module
public import Solution.TapeLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The selected four-piece circuit solves the weak equation at its fitted offset. -/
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

theorem Compared.recovery (H : Compared l P A L ρ R r h d q X Y) :
    Twin (zone l) (lift d) (actualY P ρ r X) (actualY P ρ r Y) (fun _ => 1) := by
  have he := ((H.noise.pair (H.noise.smooth P.smooth_xf)).smooth
    (Tilt.signedGraph_smooth P.strong)).comp (initial l)
  have hr : (fun p : Zone ι => R p.1^2) =O[zone l] fun _ => (1:ℝ) := by
    simpa using (H.left.zoom.bounded.comp_tendsto (initial l)).pow 2
  refine (he.add (H.y.trans hr)).congr ?_ ?_
  · filter_upwards [H.left.recovery,(initial l).eventually H.left.fold] with p hp hf
    rw [hp,Tilt.height,← hf,signed_graph P.strong]
  filter_upwards [H.right.recovery,(initial l).eventually H.right.fold] with p hp hf
  rw [hp,Tilt.height,← hf,signed_graph P.strong]

theorem Compared.laws (H : Compared l P A L ρ R r h d q X Y) :
    (fun p => W₂ (Circuit.laws P ρ r X p) (Circuit.laws P ρ r Y p)) =O[zone l] lift d :=
  H.close.restored H.recovery.gap

def slowRate (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  (r p.1)^2 * (stateX (slices P ρ r X) p+(X p.1).cell P ρ (r p.1) (p.2.1/4)
    -b*actualY P ρ r X p)

namespace Consistent
variable (H : Consistent l P A L ρ R r h X)
include H

theorem recovery_flow :
    Moving l (slices P ρ r X) (actualY P ρ r X) (slowRate P ρ r X) := by
  have hy := (Moving.base (fun i => Tilt.height K ((X i).σ^2))).add H.field
  refine hy.congr (EventuallyEq.symm H.recovery) ?_
  filter_upwards [H.recovery,(initial l).eventually H.fold] with p hp hf
  have he : stateX (slices P ρ r X) p = P.xf (X p.1).σ+zed P ρ r X p := rfl
  have ho : offset P ρ r X (slot p) = (X p.1).fit P ρ (r p.1) (p.2.1/4) := rfl
  rw [zero_add,slowRate,he,hf,Tape.cell,Tilt.offset,hp,changeY,ho]
  ring

theorem timed_laws :
    ∀ᶠ i in l, ∀ m, Timed K b ((X i).cell P ρ (r i) (m/4)) ((r i)^2) ((X i).σ^2)
      ((X i).pace P ρ (r i) m) ((X i).laws P ρ (r i) m) := by
  filter_upwards [H.good.valid,H.good.center,H.travel,H.recovery_flow] with i hi hc hx hy
  intro m
  refine timed (u := slices P ρ r X i) (i := m) (N := (X i).recover P ρ (r i) m)
    H.good.params hi (fun t ht => (hc m t ht).1) (hy.2 m).cont ?_
  intro t ht
  have hd := point_rate ((hx.2 m).deriv _ ht) ((hy.2 m).deriv _ ht)
  refine hd.congr_deriv ?_
  let v := (X i).volts P ρ (r i) m t
  let j := feedbackLaw (X i).σ v ((X i).track P ρ (r i) m t)
  let w := (X i).speed P ρ (r i) m t
  let c := (X i).pace P ρ (r i) m t
  let a := (X i).cell P ρ (r i) (m/4)
  let y := f v+(X i).σ*j-w
  change point (c*w) (c*((r i)^2*(v+a-b*y))) = c • meanField b a (X i).σ (r i) v y j
  rw [meanField,show f v-y+(X i).σ*j = w by unfold y; ring]
  ext k
  fin_cases k <;> simp

end Consistent
end KineticCanards.Circuit
