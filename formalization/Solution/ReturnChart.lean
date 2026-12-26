module
public import Solution.IntegralChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Regularized periodic boundary value in the signed-height coordinate. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

structure Data where
  h : Surface
  Q : Surface
  smooth : ContDiff ℝ ∞ h
  target : ContDiff ℝ ∞ Q
  pos : ∀ p, 0 < h p

namespace Data
variable (H : Data)

def J := anti H.h
def W (p : ℝ × ℝ) := exp (H.J p)
def N := anti (fun p => H.h p * H.W p * H.Q p)
def M (p : ℝ × ℝ) := evenSum H.N p / evenSum H.W p
def T (p : ℝ × ℝ) := H.W (p.1,-p.2) * H.M p - H.N (p.1,-p.2)
def slope := divided (right H.T)

theorem js : ContDiff ℝ ∞ H.J := anti_smooth H.smooth
theorem ws : ContDiff ℝ ∞ H.W := H.js.exp
theorem ns : ContDiff ℝ ∞ H.N := anti_smooth ((H.smooth.mul H.ws).mul H.target)

theorem basis (σ : ℝ) :
    Basis (along H.h σ) (along H.Q σ) (along H.J σ) (along H.N σ) :=
  ⟨anti_deriv H.smooth σ,anti_deriv ((H.smooth.mul H.ws).mul H.target) σ⟩

theorem wd (σ s : ℝ) : HasDerivAt (along H.W σ) (H.W (σ,s)*H.h (σ,s)) s :=
  ((H.basis σ).prim s).exp

theorem weight_mono (σ : ℝ) : StrictMono (along H.W σ) := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(H.wd σ s).deriv]
  exact mul_pos (exp_pos _) (H.pos _)

theorem den_pos (σ s : ℝ) : 0 < evenSum H.W (σ,s) := by
  rcases lt_trichotomy s 0 with hs|rfl|hs
  · apply pos_of_mul_neg_right _ hs.le
    rw [evenSum_eq H.ws]
    exact sub_neg.mpr (H.weight_mono σ (show s < -s by linarith))
  · rw [evenSum_zero,(right_deriv H.ws σ 0).unique (H.wd σ 0)]
    exact mul_pos two_pos (mul_pos (exp_pos _) (H.pos _))
  · apply pos_of_mul_pos_right _ hs.le
    rw [evenSum_eq H.ws]
    exact sub_pos.mpr (H.weight_mono σ (show -s < s by linarith))

theorem ms : ContDiff ℝ ∞ H.M :=
  (evenSum_smooth H.ns).div (evenSum_smooth H.ws) (fun p => (H.den_pos p.1 p.2).ne')

theorem ts : ContDiff ℝ ∞ H.T :=
  ((mirror_smooth H.ws).mul H.ms).sub (mirror_smooth H.ns)

theorem ss : ContDiff ℝ ∞ H.slope := divided_smooth (right_smooth H.ts)

theorem m_eq (σ : ℝ) (hs : s ≠ 0) : H.M (σ,s) = endpoint (along H.J σ) (along H.N σ) s := by
  change _ = (H.N (σ,s)-H.N (σ,-s))/(H.W (σ,s)-H.W (σ,-s))
  rw [← evenSum_eq H.ws,← evenSum_eq H.ns,mul_div_mul_left _ _ hs]
  rfl

theorem zero (σ : ℝ) : H.M (σ,0) = H.Q (σ,0) := by
  rw [M,evenSum_zero,evenSum_zero,(right_deriv H.ws σ 0).unique (H.wd σ 0),
    (right_deriv H.ns σ 0).unique ((H.basis σ).flux 0)]
  change (2*(H.h (σ,0)*H.W (σ,0)*H.Q (σ,0)))/(2*(H.W (σ,0)*H.h (σ,0))) = _
  have h₁ := H.pos (σ,0)
  have h₂ : 0 < H.W (σ,0) := exp_pos _
  field_simp

theorem m_deriv (σ : ℝ) : HasDerivAt (along H.M σ) 0 0 := by
  have he : along H.M σ ∘ Neg.neg = along H.M σ := by
    ext t
    simp [M,along,evenSum_neg]
  have h : HasDerivAt (along H.M σ) _ 0 := right_deriv H.ms σ 0
  have h' : HasDerivAt (along H.M σ) (right H.M (σ,0)) (-(0:ℝ)) := by simpa using h
  have hc := h'.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  rw [he] at hc
  have hx := h.unique hc
  rwa [show right H.M (σ,0) = 0 by linarith] at h

end Data
end KineticCanards.Variance
