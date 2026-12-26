module
public import Solution.VarianceTravel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Variance at the upward crossing and the exact endpoint identities on both sides. -/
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


def prior (i : ι × ℕ) := (i.1,i.2+1)
theorem prior_map (l : Filter ι) : Tendsto prior (rows l) (rows l) :=
  across_map (rows_fst l) (Eventually.of_forall fun _ => trivial)

def crossing (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (i : ι × ℕ) :=
  atStep uR (temp P ρ r X) i 0
def crest (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (i : ι × ℕ) :=
  atStep dR (temp P ρ r X) i 0
def trough (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (i : ι × ℕ) :=
  atStep dL (temp P ρ r X) i 1

theorem zero_up (i : ι × ℕ) :
    atStep uR (zed P ρ r X) i 0 = 0 := by
  simp [atStep,zed,readAt,Tape.height,Leg.height,Leg.z,Stage.coord,Stage.root]

theorem zero_identity (i : ι × ℕ) :
    atStep uR (conserved P ρ r X) i 0 = crossing P ρ r X i := by
  change P.invariant ((X i.1).σ,atStep uR (zed P ρ r X) i 0) _ = _
  rw [zero_up,P.invariant_zero]
  rfl

theorem glued_step {X : ι → Slice} {F G : Zone ι → ℝ} (H : Moving l X F G) :
    ∀ᶠ i in rows l, atStep uL F i 1 = atStep uR F i 0 ∧
      atStep dL F i 1 = atStep uL F i 0 ∧ atStep uR F (prior i) 1 = atStep dR F i 0 := by
  filter_upwards [(rows_fst l).eventually H] with i hi
  have hh := glued_iff.mp hi.1 i.2
  exact ⟨hh.1,hh.2.1,hh.2.2.2⟩

theorem Admissible.delta_left (H : Admissible l P A L ρ R r h X) :
    delta uL (conserved P ρ r X) =ᶠ[rows l] fun i => crossing P ρ r X i-
      P.invariant ((X i.1).σ,-bottom P ρ r X i) (trough P ρ r X i) := by
  filter_upwards [glued_step H.invariant] with i hi
  rw [delta,displacement,hi.1,zero_identity,← hi.2.1,← dL_end]
  rfl

theorem Admissible.delta_right (H : Admissible l P A L ρ R r h X) :
    (fun i => delta uR (conserved P ρ r X) (prior i)) =ᶠ[rows l] fun i =>
      P.invariant (peakPoint X i) (crest P ρ r X i)-crossing P ρ r X (prior i) := by
  filter_upwards [glued_step H.invariant] with i hi
  rw [delta,displacement,hi.2.2,zero_identity,peakPoint,← dR_start]
  rfl

theorem ideal_iff (P : Physical K b Rm) (X : ι → Tape) (i : ι × ℕ) :
    P.F ((X i.1).σ,-ideal P X i) = -P.F (peakPoint X i) := by
  have he : dilation 0 = 1 := by nlinarith [dilation_eq (t := 0) (by norm_num),dilation_pos 0]
  rw [ideal,landing_height,he,mul_one]
  rfl

theorem Compared.crossing (H : Compared l P A L ρ R r h d q X Y) :
    Twin (rows l) (row d) (Circuit.crossing P ρ r X) (Circuit.crossing P ρ r Y) (fun _ => 1) :=
  H.temperature.comp (atStep_map l uR (show (0:ℝ) ∈ seg by simp))
end KineticCanards.Circuit
