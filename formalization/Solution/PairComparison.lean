module
public import Solution.PairEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A differential comparison for the signed-height integral. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}


variable {a c p q x y B : ℝ}

theorem den_estimate (ha : a ∈ Icc (1:ℝ) (7/2)) (hc : c ∈ Icc (1:ℝ) (7/2))
    (hs : s ∈ Ioc (0:ℝ) (6/5)) (hp : 0 < p) (hq : 0 < q) (he : 2*s*q ≤ p-q) :
    s*(a*p+c*q) ≤ 77/10*(p-q) := by
  have hh : 0 ≤ p-q := (by have := hs.1; positivity : 0 ≤ 2*s*q).trans he
  have hg : s*(p+q) ≤ 11/5*(p-q) := by
    linarith [mul_le_mul_of_nonneg_right hs.2 hh]
  have hid : a*p+c*q ≤ 7/2*(p+q) := by
    linarith [mul_le_mul_of_nonneg_right ha.2 hp.le,mul_le_mul_of_nonneg_right hc.2 hq.le]
  linarith [mul_le_mul_of_nonneg_left hid hs.1.le]

theorem num_estimate (ha : 1 ≤ a) (hc : 1 ≤ c) (hs : 0 < s)
    (he : 0 ≤ p-q) (hg : 2*s ≤ x-y) :
    pairMean a c x y * (a*p+c*q) + s*(p-q) ≤ a*p*x+c*q*y := by
  have hh : a+c ≤ 2*a*c := by nlinarith
  have h₀ : 0 < a := by linarith
  have h₁ : 0 < c := by linarith
  have hj : s*(a+c) ≤ a*c*(x-y) := by
    linarith [mul_le_mul_of_nonneg_left hh hs.le,mul_le_mul_of_nonneg_left hg
      (show 0 ≤ a*c by positivity)]
  apply (mul_le_mul_iff_left₀ (add_pos h₀ h₁)).mp
  have hr := mul_le_mul_of_nonneg_right hj he
  have hf := pairMean_eq (x := x) (y := y) h₀ h₁
  linarith only [hr,congrArg (fun z => z*(a*p+c*q)) hf]

theorem compare_rate (ha : a ∈ Icc (1:ℝ) (7/2)) (hc : c ∈ Icc (1:ℝ) (7/2))
    (hs : s ∈ Ioc (0:ℝ) (6/5)) (hp : 0 < p) (hq : 0 < q) (he : 2*s*q ≤ p-q)
    (hg : 2*s ≤ x-y) (hb : B ≤ pairMean a c x y) :
    2*s/10*(p-q) + (B+s^2/10)*(a*p+c*q) ≤ a*p*x+c*q*y := by
  have hh : 0 ≤ p-q := (by have := hs.1; positivity : 0 ≤ 2*s*q).trans he
  have h₀ : 0 < a := by linarith [ha.1]
  have h₁ : 0 < c := by linarith [hc.1]
  have hm := mul_le_mul_of_nonneg_left (den_estimate ha hc hs hp hq he) hs.1.le
  have hn := num_estimate ha.1 hc.1 hs.1 hh hg
  linarith only [hm,hn,mul_le_mul_of_nonneg_right hb (show 0 ≤ a*p+c*q by positivity),
    mul_nonneg hs.1.le hh]

theorem compare_on {f : ℝ → ℝ} (hA : 0 < A) (hc : Continuous f)
    (hd : ∀ s ∈ Ioo 0 A, ∃ d, HasDerivAt f d s ∧ 0 ≤ d) : f 0 ≤ f A := by
  have hm : MonotoneOn f (Icc 0 A) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc.continuousOn
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    obtain ⟨d,h,e⟩ := hd t ht
    exact e.trans_eq h.deriv.symm
  exact hm (left_mem_Icc.mpr hA.le) (right_mem_Icc.mpr hA.le) hA.le

end KineticCanards.Variance
