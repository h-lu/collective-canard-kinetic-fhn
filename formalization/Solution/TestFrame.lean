module
public import Solution.RowEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Derivative envelopes with enough room to absorb lower derivative terms. -/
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


structure Frame where
  degree : ℕ → ℕ
  factor : ℕ → ℝ
  pos : ∀ j, 0 < factor j
  mono : ∀ j, degree j ≤ degree (j+1)
  steep : ∀ j : ℕ, 4*((j:ℝ)+1)^2*factor j ≤ factor (j+1)

def Frame.size (F : Frame) (n : ℕ) (u : ℝ) := F.factor n*weight (F.degree n) u
def Fits (D : Frame) (f : ℝ → ℝ) := ∀ n : ℕ, 0 < n → ∀ u, |jet n f u| ≤ D.size n u
def Frame.ball (D : Frame) := {f : ℝ → ℝ | ContDiff ℝ ∞ f ∧ f 0 = 0 ∧ Fits D f}

namespace Frame
variable (D : Frame)

theorem positive (n : ℕ) (u : ℝ) : 0 < D.size n u := mul_pos (D.pos _) (Tests.positive ..)

theorem control (n : ℕ) : Poly (fun _ : ι => D.size n) := (Poly.const _).mul (weight_poly _)
theorem growth (n : ℕ) (u : ℝ) : 4*((n:ℝ)+1)^2*D.size n u ≤ D.size (n+1) u := by
  rw [size,size,← mul_assoc]
  exact mul_le_mul (D.steep _) (weight_grows (D.mono _) _) (Tests.positive ..).le (D.pos _).le

theorem increasing (u : ℝ) : Monotone (fun n => D.size n u) := by
  apply monotone_nat_of_le_succ
  exact fun n => (le_mul_of_one_le_left (D.positive ..).le
    (by nlinarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ 4*((n:ℝ)+1)^2)).trans (D.growth ..)

theorem reserve {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n+1) (u : ℝ) :
    j*((↑(j-1:ℕ):ℝ))*D.size i u ≤ D.size (n+1) u/4 ∧
      j*D.size i u ≤ D.size (n+1) u/4 := by
  have hv : (j:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hj
  have hw : (↑(j-1:ℕ):ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (show j-1 ≤ n+1 by omega)
  have hp := D.positive i u
  have ha := D.increasing u hi
  dsimp at ha
  have he : (j:ℝ)*(↑(j-1:ℕ):ℝ) ≤ ((n:ℝ)+1)^2 := by rw [sq]; gcongr
  have ht : (j:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨by linarith [D.growth n u,mul_le_mul he ha hp.le (sq_nonneg _)],
    by linarith [D.growth n u,mul_le_mul ht ha hp.le (sq_nonneg _)]⟩

theorem family (hf : ∀ i, ContDiff ℝ ∞ (φ i)) (hg : ∀ i, Fits D (φ i)) (h₀ : Poly φ) :
    Bundle φ := by
  refine ⟨hf,fun n => ?_⟩
  rcases n.eq_zero_or_pos with hn|hn
  · simpa [hn,jet] using h₀
  exact (D.control n).mono fun i u => (hg i _ hn u).trans (le_abs_self _)

theorem box : Box D.ball := by
  apply D.family (fun i => i.property.1) (fun i => i.property.2.2)
  obtain ⟨m,C,hc,h⟩ := D.control (ι := D.ball) 1
  refine ⟨m+1,C,hc,fun i u => ?_⟩
  have hs := i.property.1
  have hd := i.property.2.2
  have hp (z : ℝ) (hz : |z| ≤ |u|) : |deriv i.val (0+z)| ≤ C*(1+|u|)^m := by
    rw [zero_add]
    have hi := hd 1 one_pos z
    simp only [jet,iteratedDeriv_succ,iteratedDeriv_zero] at hi
    exact hi.trans ((le_abs_self _).trans ((h i z).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hc.le)))
  have hx := scalar_one ((contDiff_infty_iff_deriv.mp hs).1) hp
  simp only [zero_add,i.property.2.1,sub_zero] at hx
  rw [pow_succ,← mul_assoc]
  linarith [show 0 ≤ C*(1+|u|)^m by positivity]

end Frame

def expand (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => C 0
  | n+1 => C (n+1)+4*((n:ℝ)+1)^2*expand C n
def degrees (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => m 0
  | n+1 => max (m (n+1)) (degrees m n)

theorem Bundle.frame (H : Bundle φ) : ∃ D : Frame, ∀ i, Fits D (φ i) := by
  choose m C hc h using (show ∀ n, ∃ m : ℕ, ∃ C > 0, ∀ i u, |jet n (φ i) u| ≤ C*(1+|u|)^m
    from H.bound)
  have hg (n : ℕ) : C n ≤ expand C n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [expand]
      have ht := (hc n).trans_le ih
      exact le_add_of_nonneg_right (by positivity)
  have hp (n : ℕ) := (hc n).trans_le (hg n)
  have hm (n : ℕ) : m n ≤ degrees m n := by cases n <;> simp [degrees]
  let D : Frame := ⟨degrees m,expand C,hp,fun n => le_max_right _ _,
    fun n => by rw [expand]; exact le_add_of_nonneg_left (hc _).le⟩
  exact ⟨D,fun i n _ u => (h n i u).trans (mul_le_mul (hg n)
    ((weight_bound ..).trans (weight_grows (hm n) u)) (by positivity) (hp _).le)⟩

end Tests
end KineticCanards.Response
