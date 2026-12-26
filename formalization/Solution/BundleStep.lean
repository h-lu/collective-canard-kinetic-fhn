module
public import Solution.BundleNoise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform first-order consistency of the implicit drift and symmetric noise step. -/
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


def tick (d : ℝ) := d^2/2
def oper (a f : ℝ → ℝ) (x : ℝ) := deriv (deriv f) x + a x*deriv f x
def forward (d : ℝ) (a : ℝ → ℝ) := move (tick d) (fun u => -a u)

def remainder (d : ℝ) (a f : ℝ → ℝ) (y : ℝ) :=
  (third d f y-third (-d) f y)/2 - d/4*
    (second (tick d) (fun x => -a x) f y + slope (tick d) (fun x => -a x) (oper a f) y)

theorem step_eq (hd : h ≠ 0) (he : forward h a u = x) (f : ℝ → ℝ) :
    noiseStep h f u = f x + tick h*oper a f x + h^3*remainder h a f u := by
  rw [noise_identity f hd]
  rw [← he]
  simp only [remainder,second,slope,forward,oper,tick]
  field_simp
  ring

namespace Bundle
theorem oper (ha : Bundle ψ) (hf : Bundle φ) :
    Bundle (fun i => Tests.oper (ψ i) (φ i)) :=
  hf.slope.slope.add (ha.mul hf.slope)

theorem remainder (ha : Bundle ψ) (hf : Bundle φ)
    (hd : ∃ B, ∀ i, |d i| ≤ B) (hp : ∀ i, d i ≠ 0) :
    Bundle (fun i => Tests.remainder (d i) (ψ i) (φ i)) := by
  have hm : ∃ B, ∀ i, |-d i| ≤ B := by simpa using hd
  have ht : ∃ B, ∀ i, |tick (d i)| ≤ B := by
    obtain ⟨B,hB⟩ := hd
    exact ⟨B^2/2,fun i => by
      rw [tick,abs_div,abs_of_pos (two_pos : (0:ℝ) < 2),abs_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hB i) _) two_pos.le⟩
  have hq : ∀ i, tick (d i) ≠ 0 := fun i => by have := hp i; unfold tick; positivity
  have h₁ := (hf.third hd hp).sub (hf.third hm (fun i => neg_ne_zero.mpr (hp i)))
  have h₂ := (hf.second_diff ha.neg ht hq).add ((ha.oper hf).first_diff ha.neg ht hq)
  unfold Tests.remainder
  simp only [div_eq_mul_inv]
  exact (h₁.mul (const _)).sub (((scalar hd).mul (const _)).mul h₂)

end Bundle
end Tests
end KineticCanards.Response
