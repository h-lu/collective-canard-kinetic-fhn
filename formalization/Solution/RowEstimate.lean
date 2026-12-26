module
public import Solution.ImplicitRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Absorption of all lower derivatives by the quadratic part of the voltage damping. -/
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


theorem Field.row_rec (H : Field a K x σ) (hf : ContDiff ℝ ∞ f) (h : ℝ) (i j : ℕ) (u : ℝ) :
    row h a f i (j+1) u =
      jac K x σ h u*row h a f (i+1) j u+
      j*jac₁ x σ h u*row h a f (i+1) (j-1) u+
      j*(↑(j-1:ℕ):ℝ)*jac₂ σ h*row h a f (i+1) (j-2) u := by
  rw [H.row_succ hf]
  let g := fun u => jet (i+1) (step h a f) (forward h a u)
  have hg : ContDiff ℝ ∞ g := (jet_smooth (H.step_smooth h hf) _).comp (H.direct h)
  match j with
  | 0 => simp [row,jet]
  | 1 =>
    simp only [Nat.cast_one,one_mul,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero]
    exact jet_jac_one hg K x σ h u
  | n+2 =>
    rw [show n+2-1 = n+1 by omega,show n+2-2 = n by omega]
    exact congrFun (jet_jac hg K x σ h n) u

lemma jac_one_bound (hs : |σ| ≤ 1) (h x u : ℝ) :
    |jac₁ x σ h u| ≤ tick h*(1+(x+σ*u)^2) := by
  have hh : 0 ≤ tick h := by unfold tick; positivity
  rw [jac₁,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*tick h)]
  have he : 2*|x+σ*u| ≤ 1+(x+σ*u)^2 := by nlinarith [sq_nonneg (|x+σ*u|-1),sq_abs (x+σ*u)]
  linarith only [mul_le_mul_of_nonneg_left he hh,
    mul_le_mul_of_nonneg_right hs (mul_nonneg hh (abs_nonneg (x+σ*u)))]

lemma jac_two_bound (hs : |σ| ≤ 1) (h : ℝ) : |jac₂ σ h| ≤ tick h := by
  have hh : 0 ≤ tick h := by unfold tick; positivity
  rw [jac₂,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right hh (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg σ) hs)

def discount (h : ℝ) := 1-80*tick h

theorem discount_pos (hh : Short h) : 1/2 ≤ discount h := by
  unfold discount; linarith [tick_le hh]
theorem discount_le (hh : Short h) : discount h ≤ 1 := by
  unfold discount; linarith [tick_pos hh]

theorem jac_gain (hk : 128 ≤ K) (hh : Short h) (x σ u : ℝ) :
    (1+27*tick h)+tick h*(1+(x+σ*u)^2)/4+tick h/4 ≤ jac K x σ h u*discount h := by
  have ht := tick_pos hh
  have he : 1+27*tick h+tick h/2 ≤ (1+127*tick h)*discount h := by
    unfold discount; nlinarith [tick_le hh]
  have hd := discount_pos hh
  have hm : 1+127*tick h+tick h*(x+σ*u)^2 ≤ jac K x σ h u := by
    unfold jac; nlinarith
  linarith only [he,mul_le_mul_of_nonneg_left hd (mul_nonneg ht.le (sq_nonneg (x+σ*u))),
    mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ discount h),
    mul_nonneg ht.le (sq_nonneg (x+σ*u))]

theorem jac_estimate {y w s p q : ℝ} {j : ℕ}
    (he : s = jac K x σ h u*y+j*jac₁ x σ h u*p+j*(↑(j-1:ℕ):ℝ)*jac₂ σ h*q)
    (hk : 128 ≤ K) (hs : |σ| ≤ 1) (hh : Short h) (hw : 0 ≤ w)
    (hf : |s| ≤ (1+27*tick h)*w)
    (h₁ : j*|p| ≤ w/4) (h₂ : j*(↑(j-1:ℕ):ℝ)*|q| ≤ w/4) :
    |y| ≤ discount h*w := by
  have ht := tick_pos hh
  have hd : 0 < jac K x σ h u := by
    have hx : 0 ≤ K-1+(x+σ*u)^2 := by linarith [sq_nonneg (x+σ*u)]
    unfold jac; positivity
  have ha : |j*jac₁ x σ h u*p| ≤ tick h*(1+(x+σ*u)^2)/4*w := by
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg j),mul_right_comm,mul_comm]
    exact (mul_le_mul (jac_one_bound hs ..) h₁ (by positivity) (by positivity)).trans_eq (by ring)
  have hb : |j*(↑(j-1:ℕ):ℝ)*jac₂ σ h*q| ≤ tick h/4*w := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)*(↑(j-1:ℕ):ℝ)),mul_right_comm,mul_comm]
    exact (mul_le_mul (jac_two_bound hs ..) h₂ (by positivity) ht.le).trans_eq (by ring)
  apply le_of_mul_le_mul_left _ hd
  rw [← abs_of_pos hd,← abs_mul,abs_of_pos hd]
  have hi := mul_le_mul_of_nonneg_right (jac_gain hk hh x σ u) hw
  rcases abs_le.mp hf with ⟨hf,hg⟩
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

end Tests
end KineticCanards.Response
