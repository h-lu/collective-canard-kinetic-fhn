module
public import Solution.PastDrain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Absorption of drift and diffusion errors in a corrected slow observable. -/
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


def momentRate (n : ℕ) (z u q : ℝ) := ((n:ℝ)+2)*source n z u q
def momentError (n : ℕ) (f g : ℝ) :=
  ((n:ℝ)+2)*((16*f)^(n+2)+(((n:ℝ)+1)*(4*g))^(n+2))

theorem moment_loss {n : ℕ} (hn : Even n) {z u r w a f g : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (hw : r^2 ≤ w) (ha : 1/4 ≤ a)
    (he : u = -r^2*a*z+r*(r+w)*f) :
    momentRate n z u (r*g) ≤ -(r^2/16)*z^(n+2) +
      w*(((n:ℝ)+2)*r*z^(n+2) + momentError n f g) := by
  have hh : 0 ≤ w := (sq_nonneg _).trans hw
  have hp := hr.1
  have hx := (even_more hn).pow_nonneg z
  have hy := (even_more hn).pow_nonneg (16*f)
  have hz := (even_more hn).pow_nonneg (((n:ℝ)+1)*(4*g))
  have h₁ := (abs_le.mp (young_product hn z (16*f))).2
  have h₂ := young_diffusion hn z (4*g)
  have h₃ : r*(r+w) ≤ 2*w := by nlinarith [hr.2]
  have h₄ : source n z u (r*g) ≤ -(r^2/8)*z^(n+2) + w*
      (r*z^(n+2)+(16*f)^(n+2)+(((n:ℝ)+1)*(4*g))^(n+2)) := by
    rw [source,he,show z^(n+1)*(-r^2*a*z+r*(r+w)*f) =
      -r^2*a*z^(n+2)+r*(r+w)*(z^(n+1)*f) by rw [pow_succ z (n+1)]; ring]
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ r*(r+w)),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg r),mul_le_mul_of_nonneg_left ha
        (mul_nonneg (sq_nonneg r) hx),mul_le_mul_of_nonneg_right h₃ hy,
      mul_le_mul_of_nonneg_right hw hz,mul_nonneg (mul_nonneg hp hh) hx,
      mul_nonneg hh hy,mul_nonneg hh hz]
  have hs : (1:ℝ) ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold momentRate momentError
  linarith only [mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans hs),
    mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg r) hx),
    mul_nonneg (sq_nonneg r) hx]

theorem error_size [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Z : ι → ProbabilityMeasure E} {a b : ι → E → ℝ} {n : ℕ}
    (ha : Scale l Z a d) (hb : Scale l Z b d) :
    (fun i => mean (Z i) (fun z => momentError n (a i z) (b i z))) =O[l]
      fun i => d i^(n+2) := by
  have h₁ := ha.const_mul 16
  have h₂ := (hb.const_mul 4).const_mul ((n:ℝ)+1)
  exact ((((h₁.pow (n+2)).add (h₂.pow (n+2))).const_mul ((n:ℝ)+2))).avg

end KineticCanards.Response
