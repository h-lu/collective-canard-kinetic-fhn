module
public import Solution.CubicPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The paired cubic contribution decreases with the common height.
The comparison is algebraic and needs no derivative of the roots. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

def bias (b t : ℝ) := t*(3-t)*(b*(1-t/3)*(2-t)-1)
def fraction (b u l s : ℝ) := (l+b*s^2)/(u+l)

theorem bias_nonpos (hb : b ∈ Icc (0:ℝ) (1/2)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    b*(1-t/3)*(2-t)-1 ≤ 0 := by
  have h₀ : 0 ≤ 1-t/3 := by linarith [ht.2]
  have h₁ : 0 ≤ 2-t := by linarith [ht.2]
  have hh := mul_le_of_le_one_right hb.1 (show 1-t/3 ≤ 1 by linarith [ht.1])
  nlinarith [hb.1,hb.2,ht.1]

theorem bias_anti (hb : b ∈ Icc (0:ℝ) (1/2)) :
    AntitoneOn (bias b) (Ioo (0:ℝ) 1) := by
  intro x hx y hy h
  have h₀ : 0 ≤ 1-y/3 := by linarith [hy.2]
  have h₁ : 0 ≤ 2-y := by linarith [hy.2]
  have h₂ : x*(3-x) ≤ y*(3-y) := by nlinarith [hx.2,hy.2]
  have h₃ : b*(1-y/3)*(2-y)-1 ≤ b*(1-x/3)*(2-x)-1 := by
    have h₄ := hb.1
    have h₅ : 0 ≤ 1-x/3 := by linarith [hx.2]
    gcongr
  unfold bias
  exact (mul_le_mul_of_nonpos_right h₂ (bias_nonpos hb hy)).trans
    (mul_le_mul_of_nonneg_left h₃ (mul_nonneg hx.1.le (by linarith [hx.2])))

theorem cubic_mono : StrictMonoOn (fun t : ℝ => t*(3-t)^2/3) (Ioo 0 1) := by
  have hd (t : ℝ) : HasDerivAt (fun t => t*(3-t)^2/3) ((3-t)*(1-t)) t := by
    have h := hasDerivAt_id' t
    convert (h.mul ((h.const_sub 3).pow 2)).div_const 3 using 1
    simp only [Pi.pow_apply]
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (by fun_prop)
  intro t ht
  have hm : t ∈ Ioo (0:ℝ) 1 := interior_subset ht
  rw [(hd t).deriv]
  exact mul_pos (by linarith [hm.2]) (by linarith [hm.2])

namespace Pair
variable (h : Pair u l s)
include h

theorem bias_eq :
    fraction b u l s * j u + (1-fraction b u l s)*j (-l) = bias b (u-l) := by
  have hu := h.right.1
  have hl := h.left.1
  unfold fraction j bias
  rw [h.height,← h.product]
  field_simp
  ring

theorem bias_mono {U L : ℝ} (h' : Pair U L A) (hb : b ∈ Icc (0:ℝ) (1/2)) (hs : s ≤ A) :
    bias b (U-L) ≤ bias b (u-l) := by
  apply bias_anti hb h.diff h'.diff
  apply (cubic_mono.le_iff_le h.diff h'.diff).mp
  have hx : s^2 = (u-l)*(3-(u-l))^2/3 := by rw [h.height,h.product]; ring
  have hy : A^2 = (U-L)*(3-(U-L))^2/3 := by rw [h'.height,h'.product]; ring
  exact hx.symm.trans_le ((pow_le_pow_left₀ h.pos.le hs 2).trans_eq hy)

theorem speed_pos (hb : 0 < b ∧ b < 1/2) :
    0 < u-b*s^2 ∧ 0 < l+b*s^2 := by
  have h1 := h.right.1
  have h2 := h.right.2
  have h3 := h.left.1
  have h4 := hb.1
  have hh : s^2 ≤ u^2 := by linarith [h.plus,show 0 ≤ u^3 by positivity]
  exact ⟨by nlinarith [hb.2, mul_le_mul_of_nonneg_right hb.2.le (sq_nonneg s)], by positivity⟩

theorem fraction_mem (hb : 0 < b ∧ b < 1/2) :
    fraction b u l s ∈ Ioo 0 1 := by
  have hp := add_pos h.right.1 h.left.1
  exact ⟨div_pos (h.speed_pos hb).2 hp, (div_lt_one hp).mpr (by linarith [(h.speed_pos hb).1])⟩

end Pair
end KineticCanards.Variance
