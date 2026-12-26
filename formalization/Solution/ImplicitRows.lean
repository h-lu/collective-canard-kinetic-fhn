module
public import Solution.ImplicitTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Derivative identities for transport by a map with quadratic Jacobian. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

namespace Tests
variable {f g a : ℝ → ℝ} {n m : ℕ} {B C : ℝ}
variable {φ ψ ξ : ι → ℝ → ℝ} {d e : ι → ℝ}


def jac₁ (x σ h u : ℝ) := 2*tick h*σ*(x+σ*u)
def jac₂ (σ h : ℝ) := tick h*σ^2

theorem jac_deriv (K x σ h u : ℝ) : HasDerivAt (jac K x σ h) (jac₁ x σ h u) u := by
  refine (((((((hasDerivAt_id' u).const_mul σ).const_add x).pow 2).const_add
    (K-1)).const_mul (tick h)).const_add 1).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,jac₁]
  ring
theorem jac_one (x σ h u : ℝ) : HasDerivAt (jac₁ x σ h) (2*jac₂ σ h) u := by
  refine ((((hasDerivAt_id' u).const_mul σ).const_add x).const_mul (2*tick h*σ)).congr_deriv ?_
  unfold jac₂
  ring

theorem jet_jac_one (hf : ContDiff ℝ ∞ f) (K x σ h u : ℝ) :
    jet 1 (fun y => jac K x σ h y*f y) u =
      jac K x σ h u*jet 1 f u + jac₁ x σ h u*f u := by
  rw [add_comm]
  simpa only [jet,iteratedDeriv_succ,iteratedDeriv_zero] using!
    ((jac_deriv K x σ h u).mul ((hf.differentiable (by simp) u).hasDerivAt)).deriv

theorem jet_jac (hf : ContDiff ℝ ∞ f) (K x σ h : ℝ) (n : ℕ) :
    jet (n+2) (fun y => jac K x σ h y*f y) =
      fun u => jac K x σ h u*jet (n+2) f u+
        (↑(n+2:ℕ):ℝ)*jac₁ x σ h u*jet (n+1) f u+
        (↑(n+2:ℕ):ℝ)*(↑(n+1:ℕ):ℝ)*jac₂ σ h*jet n f u := by
  induction n with
  | zero =>
    funext u
    have he : jet 1 (fun y => jac K x σ h y*f y) =
        fun u => jac K x σ h u*jet 1 f u+jac₁ x σ h u*f u := funext (jet_jac_one hf K x σ h)
    rw [show jet (0+2) _ = deriv (jet 1 (fun y => jac K x σ h y*f y)) from iteratedDeriv_succ,he]
    refine (((jac_deriv K x σ h u).mul (jet_deriv hf 1 u)).add
      ((jac_one x σ h u).mul (jet_deriv hf 0 u))).congr_deriv ?_ |>.deriv
    simp only [jet,iteratedDeriv_zero]; push_cast; ring
  | succ n ih =>
    funext u
    rw [show jet (n.succ+2) (fun y => jac K x σ h y*f y) = deriv
      (jet (n+2) (fun y => jac K x σ h y*f y)) from iteratedDeriv_succ,ih]
    refine ((((jac_deriv K x σ h u).mul (jet_deriv hf (n+2) u)).add
      (((jac_one x σ h u).const_mul (↑(n+2:ℕ):ℝ)).mul (jet_deriv hf (n+1) u))).add
      ((jet_deriv hf n u).const_mul ((↑(n+2:ℕ):ℝ)*(↑(n+1:ℕ):ℝ)*jac₂ σ h))).congr_deriv ?_ |>.deriv
    push_cast
    ring

def row (h : ℝ) (a f : ℝ → ℝ) (i j : ℕ) := jet j (fun u => jet i (step h a f) (forward h a u))

theorem Field.row_zero (H : Field a K x σ) (hf : ContDiff ℝ ∞ f) (h : ℝ) (j : ℕ) :
    row h a f 0 j = noiseStep h (jet j f) := by
  unfold row
  simp only [jet,iteratedDeriv_zero,step,H.left]
  exact noise_jet hf h j

theorem Field.row_succ (H : Field a K x σ) (hf : ContDiff ℝ ∞ f) (h : ℝ) (i j : ℕ) :
    row h a f i (j+1) = jet j (fun u => jac K x σ h u*jet (i+1) (step h a f) (forward h a u)) := by
  unfold row
  rw [jet,iteratedDeriv_succ']
  congr 1
  funext u
  exact (((jet_deriv (H.step_smooth h hf) i _).comp u (H.direct_deriv h u)).congr_deriv
    (mul_comm ..)).deriv

end Tests
end KineticCanards.Response
