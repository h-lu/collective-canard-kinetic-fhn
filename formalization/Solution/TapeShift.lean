module
public import Solution.SelfForcing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Consistency of the centered measures under deletion of any number of excursions. -/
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


theorem Tape.drop_speed (X : Tape) (P : Physical K b Rm) (ρ r : ℝ) (k m : ℕ) :
    (X.drop k).speed P ρ r m = X.speed P ρ r (m+4*k) := by
  simp [Tape.speed,drop_leg,side]

theorem Tape.drop_height (X : Tape) (P : Physical K b Rm) (ρ r : ℝ) (k m : ℕ) :
    (X.drop k).height P ρ r m = X.height P ρ r (m+4*k) := by
  simp [Tape.height,drop_leg,side]

def Tape.track (X : Tape) (P : Physical K b Rm) (ρ r : ℝ) := (X.path P ρ r).law K b

theorem Admissible.drop (H : Admissible l P A L ρ R r h X) (k : ι → ℕ) :
    Admissible l P A L ρ R r h (fun i => (X i).drop (k i)) := by
  refine ⟨H.room,H.zoom,H.data.mono fun i hi m => ?_⟩
  rw [Tape.drop_block]
  exact hi _

theorem Given.drop (H : Given l P A L ρ R r h U) (k : ι → ℕ) :
    Given l P A L ρ R r h (fun i => (U i).drop (k i)) :=
  ⟨H.room,H.zoom,H.data.mono fun _ hi => ⟨hi.small,fun _ => hi.peaks _⟩⟩

set_option maxHeartbeats 900000 in
theorem Admissible.drop_track (H : Admissible l P A L ρ R r h X) (k : ι → ℕ) :
    ∀ᶠ i in l, ∀ m, ∀ t ∈ seg,
      ((X i).drop (k i)).track P ρ (r i) m t = (X i).track P ρ (r i) (m+4*k i) t := by
  let Y (i : ι) : Slice := ⟨(X i).path P ρ (r i),4*k i⟩
  let Z := slices P ρ r (fun i => (X i).drop (k i))
  have hi (i : ι) : (Z i).input = (Y i).input := by
    change (((X i).drop (k i)).path P ρ (r i)).offset 0 = _
    rw [Tape.drop_path]; rfl
  have hs : stateX Z =ᶠ[zone l] stateX Y := Eventually.of_forall fun p =>
    congrArg (fun w : Path => w.x p.2.1 p.2.2) (hi _)
  have hc : Response.clock Z =ᶠ[zone l] Response.clock Y := Eventually.of_forall fun p =>
    congrArg (fun w : Path => w.c p.2.1 p.2.2) (hi _)
  have hz : Good l K b Z := (H.drop k).good
  have hy : Good l K b Y :=
    ⟨hz.params,H.good.valid,hz.positive,hz.long.mono fun i h => hi i ▸ h,
      hz.small,hz.height.congr' hs .rfl⟩
  have hh := hz.agree hy .rfl .rfl hc hs
  filter_upwards [hh] with i h
  intro m t ht
  simpa only [Z,Y,slices,Tape.slice,Slice.law,Tape.track,Nat.add_zero] using h m t ht

def localForce (K b r σ x v : ℝ) (μ : ProbabilityMeasure Plane) :=
  let a := (σ,x)
  let m := fun n : ℕ => Mixed μ Response.U (fun z => Response.V z^n)
  let M := fun n => m n (fun _ => 1)
  let e := fun f => m 0 f-M 0*Reference.law K a f
  let g := fun u => Poisson.H (a,u)
  let f := fun u => Poisson.A K (a,u)
  let l := e g
  let D := fun φ => m 0 (Tests.oper f φ)-σ*l*m 0 (deriv φ)-r*m 1 (deriv φ)+
    (↑(0:ℕ):ℝ)*r*m (0-1) (fun u => u*φ u)-(↑(0:ℕ):ℝ)*r^2*b*m 0 φ
  D g-(D (fun _ => 1)*Reference.law K a g+M 0*(v*Reference.dx K a g))+
    v*e (fun u => Poisson.shiftDir Poisson.H (a,u))+r^2*b*l

theorem Tape.force_eq (X : Tape) (P : Physical K b Rm) (ρ r : ℝ) (m : ℕ) (s : ℝ) :
    X.force P ρ r m s =
      localForce K b r X.σ (P.xf X.σ+X.height P ρ r m s) (X.speed P ρ r m s)
        (X.track P ρ r m s) := rfl

theorem Admissible.drop_push (H : Admissible l P A L ρ R r h X) (k : ι → ℕ) :
    ∀ᶠ i in l, ((X i).drop (k i)).push P ρ (r i) =
      fun n => (X i).push P ρ (r i) (n+k i) := by
  filter_upwards [H.drop_track k] with i hi
  funext n j t
  by_cases ht : t ∈ seg
  · simp only [Tape.push,Tape.factor,ite_eq_left ht,Tape.force_eq,Tape.drop_speed,Tape.drop_height,
      hi _ _ (back_mem _ ht),idx_add]
    rfl
  simp [Tape.push,Tape.factor,ht]
end KineticCanards.Circuit
