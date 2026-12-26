module
public import Solution.PairRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Control of the change of weight induced by the voltage response. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}


def balance (a c : ℝ) := a/(a+c)

theorem balance_mem {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    balance a c ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos ha (add_pos ha hc),(div_lt_one (add_pos ha hc)).mpr (by linarith)⟩

theorem balance_eq {a c x y r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    let p := c/(a+c)
    (balance (r*x/a) (r*y/c) - p) * (p*x+(1-p)*y) = p*(1-p)*(x-y) := by
  dsimp only [balance]
  field_simp
  ring

theorem balance_estimate {a c x y r : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 49/100 ≤ x) (hy : 49/100 ≤ y) (hr : 0 < r)
    (hs : 0 < s) (hg : x-y ∈ Icc 0 (4*s*(1/127)^2)) :
    balance (r*x/a) (r*y/c) - c/(a+c) ∈ Icc 0 (s/1000) := by
  let p := c/(a+c)
  have hp : p ∈ Ioo (0:ℝ) 1 := ⟨by unfold p; positivity,(div_lt_one (by positivity : 0 < a+c)).mpr
    (by linarith)⟩
  have h₀ : 0 ≤ p*(1-p) := mul_nonneg hp.1.le (by linarith [hp.2])
  have h₁ : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
  have h₂ : 49/100 ≤ p*x+(1-p)*y := by
    linarith [mul_le_mul_of_nonneg_left hx hp.1.le,
      mul_le_mul_of_nonneg_left hy (show 0 ≤ 1-p by linarith [hp.2])]
  have he := balance_eq ha hc (show 0 < x by linarith) (show 0 < y by linarith) hr
  have hz : 0 < p*x+(1-p)*y := by linarith
  constructor <;> apply (mul_le_mul_iff_left₀ hz).mp
  · rw [zero_mul]
    exact (mul_nonneg h₀ hg.1).trans_eq he.symm
  · refine he.trans_le ((mul_le_mul h₁ hg.2 hg.1 (by norm_num)).trans ?_)
    nlinarith

namespace Pair
variable (h : Pair u l s)
include h

theorem g_gap (hK : 128 ≤ K) :
    g K (j u)-g K (j (-l)) ∈ Icc 0 (4*s*(1/127)^2) := by
  obtain ⟨ha,ha'⟩ := g_bounds hK h.j_bounds.1
  obtain ⟨hc,hc'⟩ := g_bounds hK h.j_bounds.2
  have ha₁ : 0 < K-j u := by linarith [h.j_bounds.1.2]
  have hc₁ : 0 < K-j (-l) := by linarith [h.j_bounds.2.2]
  have he : g K (j u)-g K (j (-l)) = (j u-j (-l))*(g K (j u)*g K (j (-l))) := by
    unfold g
    field_simp
    ring
  rw [he,sq (1/127:ℝ)]
  have hz : 0 ≤ j u - j (-l) := by linarith [h.gap_bounds.1,h.pos]
  exact ⟨by positivity,mul_le_mul h.gap_bounds.2 (mul_le_mul ha' hc' hc.le (by norm_num))
    (by positivity) (by linarith [h.pos])⟩

theorem weight (hK : 128 ≤ K) (hb : 49/100 < b ∧ b < 1/2) :
    balance (rate K b u s) (rate K b (-l) (-s)) - fraction b u l s ∈ Icc 0 (s/1000) := by
  obtain ⟨ha,hc⟩ := h.speed_pos ⟨by linarith [hb.1],hb.2⟩
  have hg : b+g K (j u)-(b+g K (j (-l))) ∈ Icc 0 (4*s*(1/127)^2) := by
    simpa only [add_sub_add_left_eq_sub] using h.g_gap hK
  have hh := balance_estimate ha hc (bg_bounds hK hb h.j_bounds.1).1
    (bg_bounds hK hb h.j_bounds.2).1 (show 0 < 4*s by linarith [h.pos]) h.pos hg
  rw [show u-b*s^2+(l+b*s^2) = u+l by ring] at hh
  unfold rate fraction
  rw [neg_sq, show -l-b*s^2 = -(l+b*s^2) by ring,
    show 4 * -s * (b+g K (j (-l))) = -(4*s*(b+g K (j (-l)))) by ring,neg_div_neg_eq]
  exact hh

end Pair
end KineticCanards.Variance
