module
public import Solution.InnerMovement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The differentiated equation across the fold, without differentiating a remainder. -/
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


theorem flux_algebra {e J F z B C D p T m w v l₀ l₁ M N : ℝ} (he : 0 < e)
    (h₁ : J*B = z-b*F^2) (h₂ : J*C = B*(w+b)-l₀) :
    e⁻¹*(J*p-e*(z-b*(F^2+D*m-p)-e*l₁))-w*p-e*(v*p)+D*(M*p+N*T) =
    J*(p/e-B-e*C)+e*(l₁-l₀+
      (-(p/e-B)*(b+w)-e*(p/e)*v+D*(b*(m/e)+p/e*M+T/e*N))) := by
  field_simp
  linear_combination e*h₁ + e^2*h₂

theorem movement (H : Consistent l P A L ρ R r h X) :
    Moving l (slices P ρ r X) (corrected P ρ r X) (flux P ρ r X) := by
  have h₁ := (H.rise.sub H.field).left (fun i => (r i^2)⁻¹)
  have h₂ := (h₁.sub (move_coeff H.toAdmissible (P.b_smooth b))).sub
    ((move_coeff H.toAdmissible P.B₁_smooth).left (ε r))
  have h₃ := (move_correction H.toAdmissible).left (fun i => (X i).σ^2)
  refine (h₂.add h₃).congr (Eventually.of_forall fun p => ?_) ?_
  · simp only [corrected,combined,noiseSq,Response.lift,ε,div_eq_inv_mul]
  filter_upwards [H.safe,(initial l).eventually H.zoom.rp] with p hs hp
  have h₀ : P.jv (pointAt P ρ r X p)*P.B₁ (pointAt P ρ r X p) =
      P.B b (pointAt P ρ r X p)*(right (P.B b) (pointAt P ρ r X p)+b)-P.planar (X p.1).σ :=
    P.correction_eq _ _
  exact flux_algebra (sq_pos_of_pos hp) hs h₀
end Core
end KineticCanards.Circuit
