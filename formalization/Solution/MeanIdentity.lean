module
public import Solution.SpeedIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The recovery coordinate of the mean and its exact derivative on each segment. -/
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


def relativeY (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  P.F (pointAt P ρ r X p)^2+(X p.1).σ^2*lag K b (slices P ρ r X) p-speed P ρ r X p

def changeY (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  r p.1^2*(zed P ρ r X p-b*relativeY P ρ r X p-r p.1^2*offset P ρ r X (slot p))

theorem Admissible.rise (H : Admissible l P A L ρ R r h X) :
    Moving l (slices P ρ r X) (fun p => P.F (pointAt P ρ r X p)^2)
      (fun p => P.jv (pointAt P ρ r X p)*speed P ρ r X p) := by
  filter_upwards [H.stages] with i hi
  refine ⟨fun m => congrArg (fun z => P.F ((X i).σ,z)^2) ((X i).glue P ρ (r i) m),
    fun m => ⟨(P.smooth.continuous.comp_continuousOn
      ((continuousOn_const (c := (X i).σ)).prodMk (hi m).position.cont)).pow 2,fun s hs => ?_⟩⟩
  have ht := ((right_deriv P.smooth (X i).σ _).comp _ ((hi m).position.deriv _ hs)).pow 2
  refine ht.congr_deriv ?_
  change _ = (X i).pace P ρ (r i) m s*(2*P.F ((X i).σ,(X i).height P ρ (r i) m s)*
    right P.F ((X i).σ,(X i).height P ρ (r i) m s)*(X i).speed P ρ (r i) m s)
  simp only [Function.comp_apply,Tape.height,Tape.speed,Tape.pace,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem Consistent.feedback (H : Consistent l P A L ρ R r h X) :
    ∀ᶠ p in zone l, (r p.1)^4*((X p.1).leg P ρ (r p.1) p.2.1).J ((side p.2.1).coord p.2.2) =
      (X p.1).σ^2*regularLoad K b (slices P ρ r X) (speed P ρ r X) p := by
  filter_upwards [(initial l).eventually H.fixed,(initial l).eventually H.zoom.rp,here l]
    with p hf hr ht
  change (r p.1)^4*(X p.1).J (p.2.1/4) (side p.2.1) ((side p.2.1).coord p.2.2) =
    (X p.1).σ^2*(X p.1).force P ρ (r p.1) p.2.1 p.2.2
  rw [← hf,Tape.push,Tape.factor,ite_eq_left ((side _).coord_mem ht),from_idx,back_coord _ ht]
  field_simp

theorem Consistent.field (H : Consistent l P A L ρ R r h X) :
    Moving l (slices P ρ r X) (relativeY P ρ r X) (changeY P ρ r X) := by
  have hh := (H.good.lag_flow H.travel).left (fun i => (X i).σ^2)
  refine ((H.rise.add hh).sub H.acceleration).congr .rfl ?_
  filter_upwards [H.feedback,H.safe,(initial l).eventually H.stages] with p hf hs hi
  have hd : acc P ρ r X p =
      P.jv (pointAt P ρ r X p)*(speed P ρ r X p-r p.1^2*P.B b (pointAt P ρ r X p))+
        r p.1^4*(offset P ρ r X (slot p)+((X p.1).leg P ρ (r p.1) p.2.1).J
          ((side p.2.1).coord p.2.2))-r p.1^2*b*speed P ρ r X p :=
    speed_identity (hi _) _
  rw [hd,mul_add ((r p.1)^4),hf,changeY,relativeY]
  simp only [regularLoad,show radial (slices P ρ r X) p = r p.1 from rfl,Response.lift]
  linear_combination (r p.1)^2*hs
end KineticCanards.Circuit
