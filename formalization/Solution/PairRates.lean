module
public import Solution.FiniteTarget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Bounds on the two rates and on the difference of the targets. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}


def rate (K b z s : ℝ) := 4*s*(b+g K (j z))/(z-b*s^2)

theorem g_bounds {q : ℝ} (hK : 128 ≤ K) (hq : q ∈ Icc (-3:ℝ) 1) :
    g K q ∈ Ioc (0:ℝ) (1/127) := by
  have h : 127 ≤ K-q := by linarith [hq.2]
  exact ⟨one_div_pos.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) h⟩

theorem bg_bounds {q : ℝ} (hK : 128 ≤ K) (hb : 49/100 < b ∧ b < 1/2)
    (hq : q ∈ Icc (-3:ℝ) 1) : b+g K q ∈ Icc (49/100:ℝ) (51/100) := by
  obtain ⟨h₁,h₂⟩ := g_bounds hK hq
  constructor <;> linarith [hb.1,hb.2]

namespace Pair
variable (h : Pair u l s)
include h

theorem right_speed (hb : 49/100 < b ∧ b < 1/2) :
    u-b*s^2 ∈ Icc (5/8*s) (19/10*s) := by
  obtain ⟨h₁,h₂⟩ := h.right
  have hp := h.pos
  have hl : s ≤ u := le_of_sq_le_sq (by linarith [h.plus, show 0 ≤ u^3 by positivity]) h₁.le
  have hu : u ≤ 19/10*s := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h₂.le (sq_nonneg u),h.plus]
  have ht : s^2 ≤ 3/4*u := by nlinarith [mul_nonneg h₁.le (sq_nonneg (u-3/2)),h.plus]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hb.2.le (sq_nonneg s),
    mul_nonneg (show 0 ≤ b by linarith [hb.1]) (sq_nonneg s)]

theorem left_speed (hb : 49/100 < b ∧ b < 1/2) :
    l+b*s^2 ∈ Icc (5/8*s) (19/10*s) := by
  obtain ⟨h₁,h₂⟩ := h.left
  have hp := h.pos
  have hl : l ≤ s := le_of_sq_le_sq (by linarith [h.minus, show 0 ≤ l^3 by positivity]) hp.le
  have hu : 5/8*s ≤ l := by
    apply le_of_sq_le_sq _ h₁.le
    nlinarith [mul_le_mul_of_nonneg_right h₂.le (sq_nonneg l),h.minus]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hb.2.le (sq_nonneg s),h.size,
    mul_nonneg (show 0 ≤ b by linarith [hb.1]) (sq_nonneg s)]

theorem rates (hK : 128 ≤ K) (hb : 49/100 < b ∧ b < 1/2) :
    rate K b u s ∈ Icc (1:ℝ) (7/2) ∧ rate K b (-l) (-s) ∈ Icc (1:ℝ) (7/2) := by
  have hh {v w : ℝ} (hv : v ∈ Icc (49/100:ℝ) (51/100)) (hw : w ∈ Icc (5/8*s) (19/10*s)) :
      4*s*v/w ∈ Icc (1:ℝ) (7/2) := by
    have hp := h.pos
    have h₀ : 0 < w := by linarith [hw.1]
    rw [mem_Icc,le_div_iff₀ h₀,div_le_iff₀ h₀]
    constructor <;> nlinarith [hv.1,hv.2,hw.1,hw.2]
  refine ⟨hh (bg_bounds hK hb h.j_bounds.1) (h.right_speed hb),?_⟩
  have he : rate K b (-l) (-s) = 4*s*(b+g K (j (-l)))/(l+b*s^2) := by
    unfold rate
    rw [neg_sq,show -l-b*s^2 = -(l+b*s^2) by ring,show 4 * -s * (b+g K (j (-l))) = -(4*s*(b+g K (j (-l)))) by ring,
      neg_div_neg_eq]
  rw [he]
  exact hh (bg_bounds hK hb h.j_bounds.2) (h.left_speed hb)

theorem target_errors (hK : 128 ≤ K) (hb : 49/100 < b) :
    ∀ v ∈ ({u,-l} : Set ℝ),
    target K b (j v) - linear (1/(b*K))*j v ∈ Icc 0 (27/320*s^2) := by
  intro v hv
  obtain rfl | rfl := (mem_insert_iff.mp hv : v = u ∨ v ∈ ({-l} : Set ℝ))
  · refine Icc_subset_Icc_right ?_ (target_bound hK hb h.j_bounds.1)
    nlinarith [pow_le_pow_left₀ h.right_bounds.1 h.right_bounds.2 2]
  · refine Icc_subset_Icc_right ?_ (target_bound hK hb h.j_bounds.2)
    linarith [h.left_bounds.2]

theorem target_gap (hK : 128 ≤ K) (hb : 49/100 < b) :
    target K b (j u) - target K b (j (-l)) ∈ Icc (2*s) (5*s) := by
  have hp := h.pos
  have h₀ := h.size
  obtain ⟨ha,ha'⟩ := h.target_errors hK hb u (by simp)
  obtain ⟨hb,hb'⟩ := h.target_errors hK hb (-l) (by simp)
  obtain ⟨hc,hc'⟩ := linear_bound (small_ratio hK ‹49/100 < b›)
  obtain ⟨hd,hd'⟩ := h.gap_bounds
  have hg : 0 ≤ j u-j (-l) := by linarith
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hc hg,mul_le_mul_of_nonneg_right hc' hg]

end Pair
end KineticCanards.Variance
