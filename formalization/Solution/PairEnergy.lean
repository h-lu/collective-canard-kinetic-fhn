module
public import Solution.PairFeedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two coercive moment inequalities for the voltage and rescaled recovery differences. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Mesh
variable {X Y : ι → Slice} {d e : ι → ℝ} {i : ℕ}


lemma even_more {n : ℕ} (hn : Even n) : Even (n+2) := hn.add (even_two)

lemma young_product {n : ℕ} (hn : Even n) (x v : ℝ) :
    |x^(n+1)*v| ≤ x^(n+2)+v^(n+2) := by
  rw [abs_mul,abs_pow,← (even_more hn).pow_abs x,← (even_more hn).pow_abs v]
  rcases le_total |v| |x| with hv|hv
  · exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans
      (by rw [← pow_succ]; exact le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv _) (abs_nonneg _)).trans
    (by rw [← pow_succ]; exact le_add_of_nonneg_left (by positivity))

lemma young_noise {n : ℕ} (hn : Even n) (x v : ℝ) :
    x^n*v^2 ≤ x^(n+2)+v^(n+2) := by
  rw [← hn.pow_abs x,← sq_abs v,← (even_more hn).pow_abs x,← (even_more hn).pow_abs v]
  rcases le_total |v| |x| with hv|hv
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv _) (by positivity)).trans
      (by rw [← pow_add]; exact le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv _) (by positivity)).trans
    (by rw [← pow_add]; exact le_add_of_nonneg_left (by positivity))

lemma young_diffusion {n : ℕ} (hn : Even n) (x a : ℝ) :
    ((n:ℝ)+1)/2*x^n*a^2 ≤ x^(n+2)+(((n:ℝ)+1)*a)^(n+2) := by
  refine le_trans ?_ (young_noise hn x (((n:ℝ)+1)*a))
  rw [mul_pow]
  have hp := hn.pow_nonneg x
  have hh : ((n:ℝ)+1)/2 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hp (sq_nonneg a))]

lemma voltage_ineq {n : ℕ} (hn : Even n) (x y u v a : ℝ) (hv : x*u ≤ -127*x^2) :
    source n x (u-8*y+v) a ≤ -100*x^(n+2)+8*y^(n+2)+v^(n+2)+(((n:ℝ)+1)*a)^(n+2) := by
  have hi := hn.pow_nonneg x
  have hy := (abs_le.mp (young_product hn x y)).1
  have hz := (abs_le.mp (young_product hn x v)).2
  unfold source
  have h₁ := young_diffusion hn x a
  have h₂ := (even_more hn).pow_nonneg x
  simp only [pow_succ] at hy hz h₁ h₂ ⊢
  linarith only [hy,hz,mul_le_mul_of_nonneg_right hv hi,h₁,h₂]

lemma recovery_ineq {n : ℕ} (hn : Even n) (hb : 1/4 ≤ b) (x y v : ℝ) :
    source n y (-b*y+x/8+v/8) 0 ≤ -(1/16)*y^(n+2)+1/8*x^(n+2)+(2*v)^(n+2) := by
  have hp := (even_more hn).pow_nonneg y
  have hv := (abs_le.mp (young_product hn y (2*v))).2
  have hx := (abs_le.mp (young_product hn y x)).2
  unfold source
  have hi := (even_more hn).pow_nonneg (2*v)
  simp only [pow_succ] at hv hx hp hi ⊢
  linarith only [hv,hx,mul_le_mul_of_nonneg_right hb hp,hi]

end KineticCanards.Response
