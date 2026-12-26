module
public import Solution.ThirdMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Signed first-moment expansion and the error in the recovery variance equation. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Tests
variable {X Y : ι → Slice} {φ ψ : ι → ℝ → ℝ} {f g : ℝ → ℝ}
variable {A B C : ι → Action} {d e w z : ι → ℝ}

variable {M N P Q : Zone ι → Action} {W : Zone ι → ℝ} {p : Zone ι}

variable {v₀ v₁ W₀ : Zone ι → ℝ} {R : ι → ℝ}

variable {v₂ a₀ a₁ W₁ W₂ : Zone ι → ℝ}

open Poisson
variable {F₀ G₀ : TestFn}


def nuResidual (K b : ℝ) (X : ι → Slice) (F₀ : TestFn) (p : Zone ι) :=
  evaluate X (mix K b X 1) F₀ p - radial X p*
    (Poisson.N K F₀ (env X p)+mass K b X 2 p*Poisson.M K F₀ (env X p))

def varianceDrift (K b : ℝ) (X : ι → Slice) (p : Zone ι) :=
  2*(covariance K (env X p)-(b+variance K (env X p))*mass K b X 2 p)

def varianceError (K b : ℝ) (X : ι → Slice) (p : Zone ι) :=
  dotMass K b X 2 p-radial X p^2*varianceDrift K b X p

theorem Good.nu_residual (G : Good l K b X) (hf : Regular F₀) :
    ∀ᶠ p in zone l,
      evaluate X (dotMix K b X 1) (solve K F₀) p+
        lagForce K b X p*evaluate X (mix K b X 1) (grad K F₀) p+
        radial X p*evaluate X (eta K b X 2) (grad K F₀) p-
        radial X p*evaluate X (eta K b X 0) (umul (solve K F₀)) p+
        radial X p^2*b*evaluate X (mix K b X 1) (solve K F₀) p =
      nuResidual K b X F₀ p := by
  filter_upwards [G.inverse hf 1,G.eta_one] with p hp hq
  have hh : evaluate X (eta K b X 1) F₀ p = evaluate X (mix K b X 1) F₀ p := hq _
  rw [nuResidual,← hh,hp,eta_eq,eta_eq,mass_zero]
  unfold Poisson.M Poisson.N umul
  simp only [Nat.cast_one,Nat.sub_self]; ring

theorem Good.variance_error (G : Good l K b X) :
    ∀ᶠ p in zone l, 2*radial X p*nuResidual K b X coord p = varianceError K b X p := by
  filter_upwards [G.dot_mass 2] with p hp
  rw [varianceError,varianceDrift,hp,nuResidual,N_coord G.params.strong,M_coord G.params.strong]
  unfold evaluate coord radial
  simp only [show (id : ℝ → ℝ) = (fun u => u) from rfl,show (2:ℕ)-1 = 1 from rfl]
  push_cast; ring

namespace Accelerating
variable (H : Accelerating l K b X Y d v₀ v₁ a₀ a₁ W W₀ R)
include H

theorem nu_expansion (hf : Regular F₀) :
    Twin (zone l) (lift d) (nuResidual K b X F₀) (nuResidual K b Y F₀) (blend X W) := by
  have hs := regular_solve H.close.params.strong hf
  have hg := regular_grad H.close.params.strong hf
  have h₁ := H.derivative hs H.first_order
  have h₂ := H.drift.mul (H.applied hg H.wide_nu)
  have h₃ := (H.close.radii.mul (H.second_moment hg)).trans H.to_blend
  have h₄ := (H.close.radii.mul (H.centered (regular_coord.mul hs) H.loop.bounds.1)).trans H.to_blend
  have h₅ := (H.eps.mul_const b).mul (H.applied hs H.wide_nu)
  exact ((((h₁.add h₂).add h₃).sub h₄).add h₅).congr
    (H.close.fst.nu_residual hf) (H.close.snd.nu_residual hf)

theorem variance_expansion :
    Twin (zone l) (lift d) (varianceError K b X) (varianceError K b Y)
      (fun p => radial X p*blend X W p) :=
  ((H.close.radii.const_mul 2).mul (H.nu_expansion regular_coord)).congr
    H.close.fst.variance_error H.close.snd.variance_error
end Accelerating
end KineticCanards.Response
