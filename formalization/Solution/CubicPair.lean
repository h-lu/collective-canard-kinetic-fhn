module
public import Solution.BranchConclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Equal heights on the cubic at zero diffusivity. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

def j (u : ℝ) := 2*u - u^2

structure Pair (u l s : ℝ) : Prop where
  right : u ∈ Ioo 0 2
  left : l ∈ Ioo 0 1
  pos : 0 < s
  plus : s^2 = u^2 - u^3/3
  minus : s^2 = l^2 + l^3/3

namespace Pair
variable (h : Pair u l s)
include h

theorem roots : 3*(u-l) = u^2 - u*l + l^2 := by
  apply mul_left_cancel₀ (add_pos h.right.1 h.left.1).ne'
  linarith [h.plus,h.minus]

theorem product : u*l = (u-l)*(3-(u-l)) := by linarith [h.roots]

theorem height : s^2 = u*l*(1-(u-l)/3) := by
  linear_combination h.plus + (u/3)*h.roots

theorem size : s ≤ 6/5 := by
  have hl := h.left.2
  have hi := h.left.1
  have hm := pow_le_one₀ hi.le hl.le (n := 3)
  nlinarith [h.minus,h.pos]

theorem diff : u-l ∈ Ioo (0:ℝ) 1 := by
  have h₀ := h.left.1
  have h₁ := h.right.2
  have hp := mul_pos h.right.1 h₀
  have he := h.product
  constructor
  · nlinarith [h.roots,sq_nonneg (u-l)]
  by_contra! hh
  nlinarith [mul_lt_mul_of_pos_left h.left.2 h.right.1]

theorem right_bounds : j u ∈ Icc (0:ℝ) (2*s) := by
  obtain ⟨h₁,h₂⟩ := h.right
  unfold j
  refine ⟨by nlinarith,le_of_sq_le_sq ?_ (by linarith [h.pos])⟩
  have hh : 0 ≤ u^3*(8/3-u) := mul_nonneg (by positivity) (by linarith)
  linarith [h.plus]

theorem left_bounds : 0 ≤ -j (-l) ∧ (j (-l))^2 ≤ 27/4*s^2 := by
  obtain ⟨h₁,h₂⟩ := h.left
  unfold j
  refine ⟨by nlinarith,?_⟩
  have hh : 0 ≤ l^2*(1-l)*(11/4+l) := mul_nonneg
    (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
  linarith [h.minus]

theorem j_bounds : j u ∈ Icc (-3:ℝ) 1 ∧ j (-l) ∈ Icc (-3:ℝ) 1 := by
  unfold j
  have h₁ := h.left
  have h₂ := h.right
  exact ⟨⟨by nlinarith [h₂.1,h₂.2],by nlinarith [sq_nonneg (u-1)]⟩,
    ⟨by nlinarith [h₁.1,h₁.2],by nlinarith [h₁.1]⟩⟩

theorem gap_eq : (j u - j (-l))^2 =
    3*(u-l)*(4-(u-l))*(2-(u-l))^2 := by
  unfold j
  linear_combination (4*(2-(u-l))^2) * h.product

theorem gap_bounds : j u - j (-l) ∈ Icc (5/2*s) (4*s) := by
  let t := u-l
  have ht : t ∈ Ioo (0:ℝ) 1 := h.diff
  have h₀ := ht.1
  have h₁ := ht.2
  have hh : s^2 = t*(3-t)^2/3 := by rw [h.height,h.product]; unfold t; ring
  have hg : (j u - j (-l))^2 = 3*t*(4-t)*(2-t)^2 := h.gap_eq
  have hz : 0 ≤ j u - j (-l) := by linarith [h.right_bounds.1,h.left_bounds.1]
  have hl : (3-t)^2 ≤ 4*(2-t)^2 := by nlinarith
  have hu : 9*(2-t)^2 ≤ 4*(3-t)^2 := by nlinarith
  constructor
  · apply le_of_sq_le_sq _ hz
    have hv := mul_le_mul_of_nonneg_left hl h₀.le
    have hj := mul_le_mul_of_nonneg_left (show 3 ≤ 4-t by linarith)
      (show 0 ≤ t*(2-t)^2 by positivity)
    linarith [show 0 ≤ t*(3-t)^2 by positivity]
  · apply le_of_sq_le_sq _ (by linarith [h.pos])
    have hv := mul_le_mul_of_nonneg_left hu h₀.le
    have hj := mul_le_mul_of_nonneg_left (show 4-t ≤ 4 by linarith)
      (show 0 ≤ t*(2-t)^2 by positivity)
    linarith

end Pair
end KineticCanards.Variance
