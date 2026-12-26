module
public import Solution.PairWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The paired target is within 9s²/100 of a decreasing function. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}


def pairMean (a c x y : ℝ) := balance a c*x+(1-balance a c)*y

theorem pairMean_eq {a c x y : ℝ} (ha : 0 < a) (hc : 0 < c) :
    pairMean a c x y * (a+c) = a*x+c*y := by
  unfold pairMean balance
  field_simp
  ring

theorem change_mean {a c x y v w p d : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hx : x-d*v ∈ Icc 0 (27/320*s^2)) (hy : y-d*w ∈ Icc 0 (27/320*s^2))
    (hb : balance a c - p ∈ Icc 0 (s/1000)) (hg : x-y ∈ Icc (2*s) (5*s)) (hs : 0 < s) :
    pairMean a c x y - d*(p*v+(1-p)*w) ∈ Icc 0 (9/100*s^2) := by
  have hh : pairMean a c x y - d*(p*v+(1-p)*w) =
      (balance a c - p)*(x-y) + p*(x-d*v) + (1-p)*(y-d*w) := by unfold pairMean; ring
  rw [hh]
  have hz := sub_nonneg.mpr hp.2.le
  have h₀ : 0 ≤ x-y := by linarith [hg.1]
  exact ⟨add_nonneg (add_nonneg (mul_nonneg hb.1 h₀) (mul_nonneg hp.1.le hx.1))
      (mul_nonneg hz hy.1),
    by linarith [mul_le_mul hb.2 hg.2 h₀ (by positivity),
      mul_le_mul_of_nonneg_left hx.2 hp.1.le, mul_le_mul_of_nonneg_left hy.2 hz,sq_nonneg s]⟩

def baseline (K b u l : ℝ) := linear (1/(b*K))*bias b (u-l)

namespace Pair
variable (h : Pair u l s)
include h

theorem endpoint (hK : 128 ≤ K) (hb : 49/100 < b ∧ b < 1/2) :
    pairMean (rate K b u s) (rate K b (-l) (-s))
      (target K b (j u)) (target K b (j (-l))) - baseline K b u l ∈ Icc 0 (9/100*s^2) := by
  unfold baseline
  rw [← h.bias_eq]
  exact change_mean (h.fraction_mem ⟨by linarith [hb.1],hb.2⟩)
    (h.target_errors hK hb.1 u (by simp)) (h.target_errors hK hb.1 (-l) (by simp))
    (h.weight hK hb) (h.target_gap hK hb.1) h.pos

theorem baseline_anti {U L : ℝ} (h' : Pair U L A) (hK : 128 ≤ K)
    (hb : 49/100 < b ∧ b < 1/2) (hs : s ≤ A) : baseline K b U L ≤ baseline K b u l :=
  mul_le_mul_of_nonneg_left (h.bias_mono h' ⟨by linarith [hb.1],hb.2.le⟩ hs)
    ((le_trans (by norm_num : (0:ℝ) ≤ 9/10) (linear_bound (small_ratio hK hb.1)).1))

end Pair
end KineticCanards.Variance
