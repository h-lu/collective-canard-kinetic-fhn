module
public import Solution.DriveFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reading the law-induced load in the original coordinates of each velocity equation. -/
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


def back (j : Stage) (t : ℝ) :=
  match j with
  | uL | dR => √t
  | uR | dL => 1-√t

theorem back_cont (j : Stage) : Continuous (back j) := by
  cases j <;> unfold back <;> fun_prop

theorem back_mem (j : Stage) (ht : t ∈ seg) : back j t ∈ seg := by
  have hp := sqrt_nonneg t
  have hh := sqrt_le_one.mpr ht.2
  cases j <;> simp only [back,mem_Icc] <;> constructor <;> linarith

theorem back_coord (j : Stage) (hs : s ∈ seg) : back j (j.coord s) = s := by
  have hh := sqrt_sq (j.root_mem hs).1
  cases j <;> simp only [back,Stage.coord,hh] <;> simp [Stage.root]

theorem coord_back (j : Stage) (ht : t ∈ seg) : j.coord (back j t) = t := by
  cases j <;> simp [back,Stage.coord,Stage.root,sq_sqrt ht.1]

abbrev Mark (ι : Type*) := ι × ℕ × Stage × ℝ
def marks (l : Filter ι) := across l fun _ => {p : ℕ × Stage × ℝ | p.2.2 ∈ seg}
def physical (p : Mark ι) : Zone ι := (p.1,idx p.2.2.1 p.2.1,back p.2.2.1 p.2.2.2)
def weight (L : ℝ) (R r : ι → ℝ) (p : Mark ι) :=
  gauge L (R p.1) (r p.1) p.2.2.1 p.2.2.2
def tag (r : ι → ℝ) (p : Mark ι) := r p.1
def read (J : ι → Drive) (p : Mark ι) := J p.1 p.2.1 p.2.2.1 p.2.2.2

theorem marks_iff {F : Mark ι → Prop} :
    (∀ᶠ p in marks l, F p) ↔ ∀ᶠ i in l, ∀ n j, ∀ t ∈ seg, F (i,n,j,t) :=
  across_iff.trans (eventually_congr (Eventually.of_forall fun _ =>
    ⟨fun h n j t ht => h (n,j,t) ht,fun h ⟨n,j,t⟩ ht => h n j t ht⟩))

theorem mark_fst (l : Filter ι) : Tendsto Prod.fst (marks l) l := across_fst ..
theorem mark_mem (l : Filter ι) : ∀ᶠ p in marks l, p.2.2.2 ∈ seg := across_mem ..
theorem physical_map (l : Filter ι) : Tendsto physical (marks l) (zone l) :=
  across_map (mark_fst l) ((mark_mem l).mono fun _ h => back_mem _ h)

def Tape.force (X : Tape) (P : Physical K b Rm) (ρ r : ℝ) (m : ℕ) (s : ℝ) :=
  regularLoad K b (fun _ : Unit => X.slice P ρ r)
    (fun p => X.speed P ρ r p.2.1 p.2.2) ((),m,s)

def Tape.factor (X : Tape) (P : Physical K b Rm) (ρ r : ℝ) : Drive := fun n j t =>
  if t ∈ seg then X.force P ρ r (idx j n) (back j t)/r^4 else 0

def Tape.push (X : Tape) (P : Physical K b Rm) (ρ r : ℝ) : Drive :=
  fun n j t => X.σ^2*X.factor P ρ r n j t

def factors (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) :=
  read fun i => (X i).factor P ρ (r i)
def pushed (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) :=
  read fun i => (X i).push P ρ (r i)

theorem factors_eq (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) :
    (fun p => regularLoad K b (slices P ρ r X) (speed P ρ r X) (physical p)/(tag r p)^4)
      =ᶠ[marks l] factors P ρ r X := by
  filter_upwards [mark_mem l] with p hp
  rw [factors,read,Tape.factor,ite_eq_left hp]; rfl

theorem Admissible.cont (H : Admissible l P A L ρ R r h X) :
    ∀ᶠ i in l, ∀ n j, ContinuousOn ((X i).push P ρ (r i) n j) seg := by
  filter_upwards [H.good.load_cont H.travel H.acceleration] with i hi
  intro n j
  have hc := (hi (idx j n)).comp (back_cont j).continuousOn (fun _ ht => back_mem j ht)
  refine (hc.div_const ((r i)^4)).congr ?_
  intro t ht
  rw [Tape.push,Tape.factor,ite_eq_left ht,mul_div_assoc']
  rfl
end KineticCanards.Circuit
