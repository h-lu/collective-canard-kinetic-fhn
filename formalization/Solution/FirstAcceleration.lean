module
public import Solution.SecondAcceleration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Improvement for the signed first recovery functional using exact zero mean. -/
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


theorem Good.dot_first (G : Good l K b X) : ∀ᶠ p in zone l, dotMass K b X 1 p = 0 := by
  have hu : ∀ᶠ p in zone l, mix K b X 0 p id = 0 :=
    zone_iff.mpr (G.center.mono fun _ hy i t ht => by rw [mix_zero]; exact (hy i t ht).1)
  filter_upwards [G.dot_mass 1,G.mass_one,hu] with p hp hq hh
  rw [hp,hq]
  simp only [Nat.sub_self,hh,mul_zero,sub_zero]

theorem Good.dot_nu (G : Good l K b X) (v₀ : Zone ι → ℝ) :
    ∀ᶠ p in zone l, ∀ f, Nice f → dotEta K b X v₀ 1 p f = dotMix K b X 1 p f := by
  filter_upwards [G.dot_first,G.mass_one] with p hp hq
  intro f _
  rw [dotEta,hp,hq]; ring

theorem Good.ref_first (G : Good l K b X) (v₀ a₀ : Zone ι → ℝ) :
    ∀ᶠ p in zone l, ∀ f, Nice f →
      (↑(1:ℕ):ℝ)*radial X p*dotMix K b X 0 p id*ref K X p f = ddRef K b X v₀ a₀ 1 p f := by
  filter_upwards [G.dot_first,G.mass_one] with p hp hq
  intro f _
  unfold ddRef ddMass
  simp [hp,hq]

namespace Accelerating
variable (H : Accelerating l K b X Y d v₀ v₁ a₀ a₁ W W₀ R)
include H

theorem dd_one : Similar (zone l) (lift d) (ddLoad K b X v₀ 1) (ddLoad K b Y v₁ 1) (blend X W) := by
  have h₁ := (H.eta_operator (H.wide_hierarchy 1).1).left H.speed
  have h₂ := (H.wide_nu.slope.left H.force_rate).add ((H.wide_derivative 1).slope.left H.drift)
  have h₃ := (H.second_order.slope.left H.close.radii).trans H.to_blend
  have h₄ := (H.dot_gamma.coord.left (H.close.radii.const_mul (↑(1:ℕ):ℝ))).trans H.to_blend
  have h₅ := (H.wide_derivative 1).left ((H.eps.const_mul (↑(1:ℕ):ℝ)).mul_const b)
  exact (((h₁.sub h₂).sub h₃).add h₄).sub h₅

theorem first_order :
    Similar (zone l) (lift d) (dotMix K b X 1) (dotMix K b Y 1) (blend X W) := by
  have hh := ((H.close.radii.const_mul (↑(1:ℕ):ℝ)).mul (H.dot_gamma.eval Nice.coord)).trans H.to_blend
  have hg := (H.close.reference.mul hh).congr (H.close.fst.ref_first v₀ a₀)
    (H.close.snd.ref_first v₁ a₁)
  exact (H.improve 1 H.blendX H.blendY H.dd_one hg).congr
    (H.close.fst.dot_nu v₀) (H.close.snd.dot_nu v₁)
end Accelerating
end KineticCanards.Response
