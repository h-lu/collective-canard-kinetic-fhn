module
public import Solution.TestFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Strict contraction on every derivative, uniformly for the frozen generators. -/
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


variable {D : Frame}

namespace Field
variable (H : Field a K x σ) (hh : Short h) (hf : ContDiff ℝ ∞ f) (hg : Fits D f)
include H hh hf hg

theorem initial (j : ℕ) (hj : 0 < j) (u : ℝ) :
    |row h a f 0 j u| ≤ (1+27*tick h)*D.size j (forward h a u) := by
  rw [H.row_zero hf,noiseStep,abs_div,abs_of_pos (two_pos : (0:ℝ) < 2),div_le_iff₀ two_pos]
  refine (abs_add_le ..).trans ((add_le_add (hg j hj _) (hg j hj _)).trans ?_)
  have he := mul_le_mul_of_nonneg_left (H.increment hh (D.degree j) u) (D.pos j).le
  unfold noiseStep at he
  unfold Frame.size
  linarith only [he]

theorem rows (i j : ℕ) (u : ℝ) :
    |row h a f (i+1) j u| ≤ discount h*D.size (i+j+1) (forward h a u) := by
  suffices hs : ∀ k : ℕ,
      (∀ l, |row h a f k (l+1) u| ≤ (1+27*tick h)*D.size (k+l+1) (forward h a u)) →
      ∀ l, |row h a f (k+1) l u| ≤ discount h*D.size (k+l+1) (forward h a u) by
    induction i generalizing j with
    | zero =>
      refine hs 0 ?_ _
      intro l
      rw [Nat.zero_add]
      exact H.initial hh hf hg (l+1) (by omega) u
    | succ i ih =>
      apply hs (i+1)
      intro l
      rw [show i+1+l+1 = i+(l+1)+1 by omega]
      exact (ih (l+1)).trans (mul_le_mul_of_nonneg_right
        (by linarith [discount_le hh,tick_pos hh]) (D.positive ..).le)
  intro k hb l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    apply jac_estimate (H.row_rec hf h k l u) H.strong H.small hh (D.positive ..).le (hb l)
    · rcases l.eq_zero_or_pos with hl|hl
      · rw [hl,Nat.cast_zero,zero_mul]; exact div_nonneg (D.positive ..).le (by norm_num)
      have he := (ih (l-1) (by omega)).trans
        (mul_le_of_le_one_left (D.positive ..).le (discount_le hh))
      exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
        (D.reserve (by omega) (by omega) _).2
    by_cases hl : l ≤ 1
    · rw [show l-1 = 0 by omega,Nat.cast_zero,mul_zero,zero_mul]
      exact div_nonneg (D.positive ..).le (by norm_num)
    have he := (ih (l-2) (by omega)).trans
      (mul_le_of_le_one_left (D.positive ..).le (discount_le hh))
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans
      (D.reserve (by omega) (by omega) _).1

theorem derivative (n : ℕ) (hn : 0 < n) (u : ℝ) :
    |jet n (step h a f) u| ≤ discount h * D.size n u := by
  rcases n with _|n
  · omega
  have he := H.rows hh hf hg n 0 (back h a u)
  simpa only [row,jet,iteratedDeriv_zero,H.right,Nat.add_zero] using he

end Field
end Tests
end KineticCanards.Response
