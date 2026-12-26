module
public import Solution.Recalibrate
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Scalar comparison after cancellation of the common voltage noise. Only
the lower bound on the secant damping enters the argument.
-/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace KineticCanards

def friction (K v w : ℝ) := K - 1 + (v^2 + v*w + w^2)/3

theorem friction_lower (K v w : ℝ) : K-1 ≤ friction K v w := by
  unfold friction
  nlinarith [sq_nonneg (v+w),sq_nonneg v,sq_nonneg w]

theorem force_difference (K m n v w x y : ℝ) :
    Gibbs.force K m w v - Gibbs.force K n y x =
    K*(m-n) - (w-y) - friction K v x * (v-x) := by
  unfold friction Gibbs.force
  ring

/-- A right-hand scalar inequality, only needed on the nonnegative region. -/
theorem damped_bound {K u t A B M : ℝ} {g g' : ℝ → ℝ}
    (hK : 128 ≤ K) (hut : u ≤ t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hu : g u ≤ M)
    (hc : ContinuousOn g (Icc u t))
    (hd : ∀ s ∈ Ico u t, HasDerivWithinAt g (g' s) (Ici s) s)
    (hh : ∀ s ∈ Ico u t, 0 ≤ g s → g' s ≤ K*A + B - (K-1) * g s) :
    g t ≤ 2*A + B + exp (u-t) * M := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let F := fun s => 2*A + B + exp (u-s) * M + δ
  have hf (s : ℝ) : HasDerivAt F (-(exp (u-s) * M)) s := by
    simpa only [mul_neg_one,neg_mul] using!
      ((((hasDerivAt_id' s).const_sub u).exp.mul_const M).const_add (2*A+B)).add_const δ
  have h₀ : g u ≤ F u := by
    simp only [F,sub_self,exp_zero,one_mul]
    linarith
  apply image_le_of_deriv_right_lt_deriv_boundary hc hd h₀ hf _ (right_mem_Icc.mpr hut)
  intro s hs he
  have hp : 0 ≤ exp (u-s) * M := mul_nonneg (exp_pos _).le hM
  unfold F at he
  have h := hh s hs (by linarith)
  rw [he] at h
  nlinarith [mul_nonneg (show 0 ≤ K-2 by linarith) (show 0 ≤ A+B+exp (u-s)*M by linarith),
    mul_pos (show 0 < K-1 by linarith) hδ]

namespace Fast

/-- A synchronous pair on a subinterval. The two endpoints suffice for
pushing the estimate forward, so the path witnesses may be chosen pointwise. -/
def Gap (K : ℝ) (m : ℝ → ℝ) (n u t : ℝ) (p q r s : Plane) : Prop :=
  r 1 = p 1 ∧ s 1 = q 1 ∧ ∃ d L : ℝ → ℝ,
    d u = p 0 - q 0 ∧ d t = r 0 - s 0 ∧ ContinuousOn d (Icc u t) ∧
    ∀ v ∈ Ico u t, K-1 ≤ L v ∧
      HasDerivWithinAt d (K*(m v-n)-(p 1-q 1)-L v*d v) (Ici v) v

variable {K : ℝ} {m : ℝ → ℝ} {n u t : ℝ} {p q r s : Plane}

theorem Gap.bound (h : Gap K m n u t p q r s) (hK : 128 ≤ K) (hut : u ≤ t)
    {σ M A : ℝ} (hσ : |σ| = 1) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hp : σ * (p 0 - q 0) ≤ M) (hm : ∀ v ∈ Icc u t, σ * (m v-n) ≤ A) :
    σ * (r 0 - s 0) ≤ 2*A + |p 1-q 1| + exp (u-t) * M := by
  obtain ⟨_,_,d,L,hu,ht,hc,hd⟩ := h
  rw [← ht]
  apply damped_bound (g := fun v => σ*d v) (g' := fun v =>
    σ * (K*(m v-n)-(p 1-q 1)-L v*d v)) hK hut hA (abs_nonneg _) hM
    (by rw [hu]; exact hp) (continuousOn_const.mul hc) (fun v hv => (hd v hv).2.const_mul σ)
  intro v hv hv'
  have h₁ := mul_le_mul_of_nonneg_right (hd v hv).1 hv'
  have h₂ := mul_le_mul_of_nonneg_left (hm v (Ico_subset_Icc_self hv)) (by linarith : 0 ≤ K)
  have h₃ := neg_le_abs (σ * (p 1 - q 1))
  rw [abs_mul,hσ,one_mul] at h₃
  linarith

theorem Gap.dist (h : Gap K m n u t p q r s) (hK : 128 ≤ K) (hut : u ≤ t)
    {M A : ℝ} (hA : 0 ≤ A) (hp : |p 0 - q 0| ≤ M) (hm : ∀ v ∈ Icc u t, |m v-n| ≤ A) :
    ‖r - s‖ ≤ 2*A + 2 * |p 1-q 1| + exp (u-t) * M := by
  have hu := h.bound hK hut (σ := 1) (by norm_num) hA ((abs_nonneg _).trans hp)
    (by simpa using (le_abs_self _).trans hp)
    (fun v hv => by simpa using (le_abs_self _).trans (hm v hv))
  have hl := h.bound hK hut (σ := -1) (by norm_num) hA ((abs_nonneg _).trans hp)
    (by simpa using (neg_le_abs _).trans hp)
    (fun v hv => by simpa using (neg_le_abs _).trans (hm v hv))
  have hb := point_norm_le (r 0-s 0) (r 1-s 1)
  rw [← point_sub,point_eta,point_eta,h.1,h.2.1] at hb
  apply hb.trans
  have ha : |r 0-s 0| ≤ 2*A + |p 1-q 1| + exp (u-t) * M :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

end Fast
end KineticCanards
