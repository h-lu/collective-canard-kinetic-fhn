module
public import Solution.CycleIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Histories of peak heights, normalized forcing, and their selected paths. -/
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


abbrev Drive := ℕ → Stage → ℝ → ℝ
structure Tape where
  σ : ℝ
  peak : ℕ → ℝ
  J : Drive

namespace Tape
variable (X : Tape)
def block (n : ℕ) : Datum := ⟨X.σ,X.peak (n+1),X.peak n,X.J n⟩
def leg (P : Physical K b Rm) (ρ r : ℝ) (m : ℕ) :=
  (X.block (m/4)).stage P ρ r (side m)
def pace (P : Physical K b Rm) (ρ r : ℝ) : Signal ℝ := fun m =>
  (X.leg P ρ r m).pace P (side m) r
def height (P : Physical K b Rm) (ρ r : ℝ) : Signal ℝ := fun m =>
  (X.leg P ρ r m).height (side m)
def speed (P : Physical K b Rm) (ρ r : ℝ) : Signal ℝ := fun m =>
  (X.leg P ρ r m).rate P (side m) r
def acc (P : Physical K b Rm) (ρ r : ℝ) : Signal ℝ := fun m =>
  (X.leg P ρ r m).change P (side m) r
def path (P : Physical K b Rm) (ρ r : ℝ) : Path :=
  ⟨r,X.σ,X.pace P ρ r,fun m s => P.xf X.σ+X.height P ρ r m s⟩
def slice (P : Physical K b Rm) (ρ r : ℝ) : Slice := ⟨X.path P ρ r,0⟩
def drop (k : ℕ) : Tape := ⟨X.σ,fun n => X.peak (n+k),fun n => X.J (n+k)⟩

@[simp] theorem leg_idx (P : Physical K b Rm) (ρ r : ℝ) (j : Stage) (n : ℕ) :
    X.leg P ρ r (idx j n) = (X.block n).stage P ρ r j := by simp [leg]
theorem drop_block (k n : ℕ) : (X.drop k).block n = X.block (n+k) := by
  simp only [block,drop,Nat.add_right_comm n 1 k]
theorem drop_leg (P : Physical K b Rm) (ρ r : ℝ) (k m : ℕ) :
    (X.drop k).leg P ρ r m = X.leg P ρ r (m+4*k) := by
  unfold leg; simp [drop_block,side,show (m+4*k)/4 = m/4+k by omega]
theorem drop_path (P : Physical K b Rm) (ρ r : ℝ) (k : ℕ) :
    (X.drop k).path P ρ r = (X.path P ρ r).offset (4*k) := by
  have hs (m : ℕ) : side (m+4*k) = side m := by simp [side]
  unfold path Path.offset pace height
  simp only [X.drop_leg,hs]; rfl
end Tape

variable {X Y : ι → Tape}
def blocks (X : ι → Tape) (p : ι × ℕ) := (X p.1).block p.2
def slices (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (i : ι) :=
  (X i).slice P ρ (r i)
def speed (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) :=
  readAt fun i => (X i).speed P ρ (r i)
def acc (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) :=
  readAt fun i => (X i).acc P ρ (r i)
def primary (R r : ι → ℝ) (p : Zone ι) := (side p.2.1).weight₁ (R p.1) (r p.1) p.2.2
def secondary (L : ℝ) (R r : ι → ℝ) (p : Zone ι) :=
  (side p.2.1).weight₂ L (R p.1) (r p.1) p.2.2
def nominal (R r : ι → ℝ) (p : Zone ι) :=
  timeScale (side p.2.1) R r (p.1,p.2.2)

structure Admissible (l : Filter ι) (P : Physical K b Rm) (A L ρ : ℝ) (R r h : ι → ℝ)
    (X : ι → Tape) : Prop where
  room : Room P A L ρ
  zoom : Zoom l R r h
  data : ∀ᶠ i in l, ∀ n, Admits Rm L (R i) (r i) (h i) ((X i).block n)

structure Compared (l : Filter ι) (P : Physical K b Rm) (A L ρ : ℝ) (R r h d q : ι → ℝ)
    (X Y : ι → Tape) : Prop where
  left : Admissible l P A L ρ R r h X
  right : Admissible l P A L ρ R r h Y
  change : Change (rows l) L (row R) (row r) (row d) (row q) (blocks X) (blocks Y)

theorem Admissible.solved (H : Admissible l P A L ρ R r h X) :
    Solved (rows l) P A L ρ (row R) (row r) (row h) (blocks X) :=
  ⟨H.room,H.zoom.comp (rows_fst l),rows_iff.mpr H.data⟩

theorem Compared.coupled (H : Compared l P A L ρ R r h d q X Y) :
    Coupled (rows l) P A L ρ (row R) (row r) (row h) (row d) (row q) (blocks X) (blocks Y)
      (fitted P ρ (row r) (blocks X)) (fitted P ρ (row r) (blocks Y)) :=
  H.left.solved.coupled H.right.solved H.change

theorem Admissible.self (H : Admissible l P A L ρ R r h X) :
    Compared l P A L ρ R r h (fun _ => 0) (fun _ => 0) X X :=
  ⟨H,H,H.solved.self.toChange⟩
end KineticCanards.Circuit
