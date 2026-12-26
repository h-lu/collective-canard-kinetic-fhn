module
public import Solution.Instantaneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The signed third moment in the second-order stationary residual. -/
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


def secondResidual (K b : ℝ) (X : ι → Slice) (F₀ : TestFn) (p : Zone ι) :=
  evaluate X (eta K b X 2) F₀ p-
    radial X p*(mass K b X 3 p*Poisson.M K F₀ (env X p))

theorem Good.second_residual (G : Good l K b X) (hf : Regular F₀) :
    ∀ᶠ p in zone l,
      evaluate X (dotMix K b X 2) (solve K F₀) p+
        lagForce K b X p*evaluate X (mix K b X 2) (grad K F₀) p+
        radial X p*evaluate X (eta K b X 3) (grad K F₀) p-
        (↑(2:ℕ):ℝ)*radial X p*evaluate X (mix K b X 1) (umul (solve K F₀)) p+
        (↑(2:ℕ):ℝ)*radial X p^2*b*evaluate X (mix K b X 2) (solve K F₀) p =
      secondResidual K b X F₀ p := by
  filter_upwards [G.inverse hf 2] with p hp
  rw [secondResidual,hp,eta_eq]
  unfold Poisson.M
  ring

namespace Accelerating
variable (H : Accelerating l K b X Y d v₀ v₁ a₀ a₁ W W₀ R)
include H

theorem applied {n : ℕ} (hf : Regular F₀)
    (he : Similar (zone l) (lift d) (mix K b X n) (mix K b Y n) W₁) :
    Twin (zone l) (lift d) (evaluate X (mix K b X n) F₀)
      (evaluate Y (mix K b Y n) F₀) W₁ :=
  he.regular (H.close.snd.mixed_acts.mono fun _ hp => hp n) hf H.close.env

theorem centered {n : ℕ} (hf : Regular F₀)
    (he : Similar (zone l) (lift d) (eta K b X n) (eta K b Y n) W₁) :
    Twin (zone l) (lift d) (evaluate X (eta K b X n) F₀)
      (evaluate Y (eta K b Y n) F₀) W₁ :=
  he.regular ((H.close.snd.eta_mass n).mono fun _ hp => hp.toActs) hf H.close.env

theorem derivative {n : ℕ} (hf : Regular F₀)
    (he : Similar (zone l) (lift d) (dotMix K b X n) (dotMix K b Y n) W₁) :
    Twin (zone l) (lift d) (evaluate X (dotMix K b X n) F₀)
      (evaluate Y (dotMix K b Y n) F₀) W₁ :=
  he.regular (H.close.snd.dot_acts n) hf H.close.env

theorem residual (hf : Regular F₀) :
    Twin (zone l) (lift d) (secondResidual K b X F₀) (secondResidual K b Y F₀) W := by
  have hs := regular_solve H.close.params.strong hf
  have hg := regular_grad H.close.params.strong hf
  have h₁ := H.derivative hs H.second_order
  have h₂ := H.drift.mul_bdd (H.applied hg (H.mix 2))
  have h₃ := (H.close.radii.mul (H.centered hg (H.wide_hierarchy 3).1)).trans H.left.budget
  have h₄ := ((H.close.radii.const_mul (↑(2:ℕ):ℝ)).mul
    (H.applied (regular_coord.mul hs) H.wide_nu)).trans H.left.budget
  have h₅ := ((H.eps.const_mul (↑(2:ℕ):ℝ)).mul_const b).mul_bdd (H.applied hs (H.mix 2))
  exact ((((h₁.add h₂).add h₃).sub h₄).add h₅).congr
    (H.close.fst.second_residual hf) (H.close.snd.second_residual hf)
end Accelerating
end KineticCanards.Response
