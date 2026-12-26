module
public import Solution.InnerData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Differentiating smooth scalar coefficients along a segment. -/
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

namespace Core
open Speed.Seam
variable {a a' c : ℝ} {D u v : ι → ℝ}


theorem move_coeff (H : Admissible l P A L ρ R r h X) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    Moving l (slices P ρ r X) (fun p => F (pointAt P ρ r X p))
      (fun p => right F (pointAt P ρ r X p)*speed P ρ r X p) := by
  filter_upwards [H.move] with i hi
  refine ⟨fun m => congrArg (fun z => F ((X i).σ,z)) (hi.1 m),
    fun m => ⟨hF.continuous.comp_continuousOn ((continuousOn_const (c := (X i).σ)).prodMk
      (hi.2 m).cont),fun t ht => ?_⟩⟩
  refine ((right_deriv hF (X i).σ _).comp t ((hi.2 m).deriv t ht)).congr_deriv ?_
  simp only [series,pointAt]
  ring

def combined (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  correction P (r p.1^2) (pointAt P ρ r X p) (temp P ρ r X p)
def dotCombined (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  correctionZ P (r p.1^2) (pointAt P ρ r X p) (temp P ρ r X p)*speed P ρ r X p+
    P.lagSlope (pointAt P ρ r X p)*heat P ρ r X p

theorem move_correction (H : Admissible l P A L ρ R r h X) :
    Moving l (slices P ρ r X) (combined P ρ r X) (dotCombined P ρ r X) := by
  have h₁ := (move_coeff H P.zeroLag_smooth).add ((move_coeff H P.slope_smooth).mul H.heat)
  have h₂ := (move_coeff H (P.lag_smooth.mul P.B₁_smooth)).left (ε r)
  refine (h₁.add h₂).congr .rfl (Eventually.of_forall fun p => ?_)
  simp only [dotCombined,correctionZ,Physical.Cz,Response.lift,ε]
  ring
end Core
end KineticCanards.Circuit
