module
public import Solution.BundleStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Increasing polynomial weights with first and second derivative bounds independent of the degree. -/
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


def base (n : ℕ) (u : ℝ) := 1+((n:ℝ)+2)^2+u^2
def weight (n : ℕ) (u : ℝ) := base n u^(n+2)
def weight₁ (n : ℕ) (u : ℝ) := ((n:ℝ)+2)*base n u^(n+1)*(2*u)
def weight₂ (n : ℕ) (u : ℝ) :=
  ((n:ℝ)+2)*((n:ℝ)+1)*base n u^n*(2*u)^2+((n:ℝ)+2)*base n u^(n+1)*2

theorem base_bound (n : ℕ) (u : ℝ) : 1+|u| ≤ base n u := by
  unfold base
  nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (|u|-1),sq_abs u]
theorem base_one (n : ℕ) (u : ℝ) : 1 ≤ base n u := (by simp : 1 ≤ 1+|u|).trans (base_bound ..)
theorem positive (n : ℕ) (u : ℝ) : 0 < weight n u :=
  zero_lt_one.trans_le (one_le_pow₀ (base_one ..))
theorem weight_bound (n : ℕ) (u : ℝ) : (1+|u|)^n ≤ weight n u := by
  exact (pow_le_pow_left₀ (by positivity) (base_bound ..) _).trans
    (pow_le_pow_right₀ (base_one ..) (by omega : n ≤ n+2))
theorem weight_grows (hm : m ≤ n) (u : ℝ) : weight m u ≤ weight n u := by
  have he : base m u ≤ base n u := by
    have ht : (m:ℝ) ≤ n := by exact_mod_cast hm
    unfold base; gcongr
  exact (pow_le_pow_left₀ (zero_le_one.trans (base_one ..)) he _).trans
    (pow_le_pow_right₀ (base_one ..) (Nat.add_le_add_right hm _))

theorem weight_smooth (n : ℕ) : ContDiff ℝ ∞ (weight n) := by
  unfold weight base
  fun_prop

theorem base_deriv (n : ℕ) (u : ℝ) : HasDerivAt (base n) (2*u) u := by
  refine (((hasDerivAt_id' u).pow 2).const_add (1+((n:ℝ)+2)^2)).congr_deriv ?_
  norm_num
theorem weight_deriv (n : ℕ) : deriv (weight n) = weight₁ n := by
  funext u
  simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.reduceSub,Nat.add_sub_cancel,show n+2-1=n+1 by omega] using! ((base_deriv n u).pow (n+2)).deriv
theorem weight_deriv₂ (n : ℕ) : deriv (weight₁ n) = weight₂ n := by
  funext u
  have he := (((base_deriv n u).pow (n+1)).const_mul ((n:ℝ)+2)).mul
    ((hasDerivAt_id' u).const_mul 2)
  refine (he.congr_deriv ?_).deriv
  simp only [Nat.cast_add,Nat.cast_one,weight₂,Nat.add_sub_cancel,Pi.pow_apply]
  ring

theorem weight_one (n : ℕ) (u : ℝ) : |weight₁ n u| ≤ weight n u := by
  have ht := zero_le_one.trans (base_one n u)
  have he : ((n:ℝ)+2)*(2*|u|) ≤ base n u := by
    unfold base; nlinarith [sq_nonneg ((n:ℝ)+2-|u|),sq_abs u]
  rw [weight₁,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+2)*base n u^(n+1)),abs_mul,
    abs_of_pos (two_pos : (0:ℝ) < 2),weight,pow_succ (base n u) (n+1)]
  linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg ht (n+1))]

theorem weight_two (n : ℕ) (u : ℝ) : |weight₂ n u| ≤ 6*weight n u := by
  have ht := zero_le_one.trans (base_one n u)
  have h₁ : ((n:ℝ)+2)*((n:ℝ)+1) ≤ base n u := by
    unfold base; nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg u]
  have h₂ : u^2 ≤ base n u := by unfold base; nlinarith [sq_nonneg ((n:ℝ)+2)]
  have h₃ : (n:ℝ)+2 ≤ base n u := by
    unfold base; nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg u]
  rw [abs_of_nonneg (by unfold weight₂; positivity : 0 ≤ weight₂ n u),weight₂,weight,pow_succ (base n u) (n+1),pow_succ (base n u) n]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (sq_nonneg _) ht) (pow_nonneg ht n),
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg (pow_nonneg ht n) ht)]

theorem weight_poly (n : ℕ) : Poly (fun _ : ι => weight n) :=
  ((Poly.const _).add (Poly.coord.pow 2)).pow _

end Tests
end KineticCanards.Response
