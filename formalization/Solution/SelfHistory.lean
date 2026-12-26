module
public import Solution.TapeShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The selected solution respects every whole-excursion shift of the data. -/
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


structure Consistent (l : Filter ι) (P : Physical K b Rm) (A L ρ : ℝ) (R r h : ι → ℝ)
    (X : ι → Tape) : Prop extends Admissible l P A L ρ R r h X where
  fixed : ∀ᶠ i in l, (X i).push P ρ (r i) = (X i).J

structure Aligned (l : Filter ι) (P : Physical K b Rm) (A L ρ : ℝ) (R r h d : ι → ℝ)
    (X Y : ι → Tape) : Prop extends Compared l P A L ρ R r h d d X Y where
  fixed : ∀ᶠ i in l, (X i).push P ρ (r i) = (X i).J
  fixed' : ∀ᶠ i in l, (Y i).push P ρ (r i) = (Y i).J

theorem Aligned.fst (H : Aligned l P A L ρ R r h d X Y) : Consistent l P A L ρ R r h X :=
  ⟨H.left,H.fixed⟩
theorem Aligned.snd (H : Aligned l P A L ρ R r h d X Y) : Consistent l P A L ρ R r h Y :=
  ⟨H.right,H.fixed'⟩
theorem Consistent.same (H : Consistent l P A L ρ R r h X) :
    Aligned l P A L ρ R r h (fun _ => 0) X X := ⟨H.self,H.fixed,H.fixed⟩

theorem Given.consistent (H : Given l P A L ρ R r h U) :
    Consistent l P A L ρ R r h (run P ρ r U) := ⟨H.admissible,H.fixed⟩

theorem Given.aligned (H : Given l P A L ρ R r h U) (G : Given l P A L ρ R r h V)
    (hg : ∀ᶠ i in l, Gap (R i) (d i) (U i) (V i)) :
    Aligned l P A L ρ R r h d (run P ρ r U) (run P ρ r V) :=
  ⟨H.paired G hg,H.fixed,G.fixed⟩

theorem Given.drop_run (H : Given l P A L ρ R r h U) (k : ι → ℕ) :
    ∀ᶠ i in l, ((U i).drop (k i)).run P ρ (r i) = (run P ρ r U i).drop (k i) := by
  filter_upwards [(H.drop k).shrinks,H.admissible.drop_push k,H.fixed,H.ball] with i hi hh hf hj
  rw [hf] at hh
  have hb : Ball L (R i) (r i) (h i) ((run P ρ r U i).drop (k i)).J :=
    ⟨fun _ => hj.cont _,fun _ => hj.size _,fun _ => hj.off _⟩
  exact congrArg ((U i).drop (k i)).withDrive (hi.identify hb hh)

theorem Given.drop_track (H : Given l P A L ρ R r h U) (k : ι → ℕ) :
    ∀ᶠ i in l, ∀ m, ∀ t ∈ seg, (((U i).drop (k i)).run P ρ (r i)).track P ρ (r i) m t =
      (run P ρ r U i).track P ρ (r i) (m+4*k i) t := by
  filter_upwards [H.drop_run k,H.admissible.drop_track k] with i hi hh
  rwa [hi]
end KineticCanards.Circuit
