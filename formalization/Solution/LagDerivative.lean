module
public import Solution.FirstAcceleration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Absorption in the smaller weight for the derivative of the lag through turns. -/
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


def newSource (K b : ℝ) (X : ι → Slice) (v₀ a₀ : Zone ι → ℝ) (p : Zone ι) (f : ℝ → ℝ) :=
  v₀ p*L₁ K X (eta K b X 0) p f-lagForce K b X p*dotMix K b X 0 p (deriv f)-
    radial X p*dotMix K b X 1 p (deriv f)-
    (a₀ p*ref₁ K X p f+v₀ p*(v₀ p*ref₂ K X p f))

theorem Good.new_source (G : Good l K b X) (v₀ a₀ : Zone ι → ℝ) :
    ∀ᶠ p in zone l, ∀ f, Nice f → newSource K b X v₀ a₀ p f =
      sourceS K b X (dotEta K b X v₀ 0) (ddEta K b X v₀ a₀ 0) (dotLag K b X v₀) p f := by
  filter_upwards [G.dot_mass 0] with p hp
  intro f _
  rw [sourceS,← dd_forcing]
  simp only [newSource,ddLoad,ddRef,ddMass,dotForce,hp,mass_zero,Nat.cast_zero]
  ring

namespace Accelerating
variable (H : Accelerating l K b X Y d v₀ v₁ a₀ a₁ W W₀ R)
include H

theorem new_source : Similar (zone l) (lift d)
    (sourceS K b X (dotEta K b X v₀ 0) (ddEta K b X v₀ a₀ 0) (dotLag K b X v₀))
    (sourceS K b Y (dotEta K b Y v₁ 0) (ddEta K b Y v₁ a₁ 0) (dotLag K b Y v₁)) W₀ := by
  have h₁ := ((H.eta_operator H.loop.bounds.1).left H.speed).trans H.square
  have h₂ := (H.dot_gamma.slope.left H.drift).trans H.square
  have h₃ := (H.first_order.slope.left H.close.radii).trans H.to_small
  exact (((h₁.sub h₂).sub h₃).sub H.ref_rate).congr
    (H.close.fst.new_source v₀ a₀) (H.close.snd.new_source v₁ a₁)

theorem remainder : Twin (zone l) (lift d)
    (remainderS X (dotEta K b X v₀ 0) (dotLag K b X v₀))
    (remainderS Y (dotEta K b Y v₁ 0) (dotLag K b Y v₁)) W₀ := by
  have hh := H.loop.bounds.1.regular ((H.close.snd.eta_mass 0).mono fun _ h => h.toActs)
    Poisson.regular_H.shift H.close.env
  refine ((H.speed.mul hh).trans H.square).congr ?_ ?_ <;>
    exact Eventually.of_forall fun _ => (add_sub_cancel_left ..).symm

theorem derivative_loop :
    LoopPair l K b X Y d (dotEta K b X v₀ 0) (ddEta K b X v₀ a₀ 0)
      (dotEta K b Y v₁ 0) (ddEta K b Y v₁ a₁ 0) (dotLag K b X v₀) (dotLag K b Y v₁) W₀ :=
  ⟨H.close,⟨H.close.fst,H.smallX,H.balanced_left 0,
    FinitePast.of_bound (H.preliminary.fst.trans H.bounded),H.remainder.fst,H.new_source.fst⟩,
    ⟨H.close.snd,H.smallY,H.balanced_right 0,FinitePast.of_bound (H.preliminary.snd.trans H.bounded),
      H.remainder.snd,H.new_source.snd⟩,H.remainder.diff,H.new_source.diff⟩

theorem lag_rate :
    Twin (zone l) (lift d) (dotLag K b X v₀) (dotLag K b Y v₁) W₀ :=
  H.derivative_loop.estimate

theorem lag_bounds :
    Twin (zone l) (lift d) (lag K b X) (lag K b Y) W ∧
    Twin (zone l) (lift d) (dotLag K b X v₀) (dotLag K b Y v₁) W₀ ∧
    Similar (zone l) (lift d) (eta K b X 0) (eta K b Y 0) W ∧
    Similar (zone l) (lift d) (dotEta K b X v₀ 0) (dotEta K b Y v₁ 0) W₀ :=
  ⟨H.loop.estimate,H.lag_rate,H.loop.bounds.1,H.derivative_loop.bounds.1⟩
end Accelerating
end KineticCanards.Response
