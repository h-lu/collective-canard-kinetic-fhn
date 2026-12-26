module
public import Solution.PairComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Comparison of the propagated endpoint with the two local targets. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}


variable {h Q J N : ℝ → ℝ} {B : ℝ}

def den (J : ℝ → ℝ) (s : ℝ) := exp (J s) - exp (J (-s))
def num (N : ℝ → ℝ) (s : ℝ) := N s - N (-s)
def endpoint (J N : ℝ → ℝ) (s : ℝ) := num N s / den J s
def localMean (h Q : ℝ → ℝ) (s : ℝ) := pairMean (h s) (h (-s)) (Q s) (Q (-s))

structure Basis (h Q J N : ℝ → ℝ) : Prop where
  prim : ∀ t, HasDerivAt J (h t) t
  flux : ∀ t, HasDerivAt N (h t*exp (J t)*Q t) t

structure Range (h Q : ℝ → ℝ) (s : ℝ) : Prop where
  size : s ∈ Ioc (0:ℝ) (6/5)
  right : h s ∈ Icc (1:ℝ) (7/2)
  left : h (-s) ∈ Icc (1:ℝ) (7/2)
  gap : 2*s ≤ Q s - Q (-s)

namespace Basis
variable (H : Basis h Q J N)
include H

theorem den_deriv (t : ℝ) :
    HasDerivAt (den J) (h t * exp (J t) + h (-t) * exp (J (-t))) t := by
  convert! (H.prim t).exp.sub (((H.prim (-t)).comp t (hasDerivAt_neg t)).exp) using 1
  simp only [Function.comp_apply]
  ring

theorem num_deriv (t : ℝ) :
    HasDerivAt (num N) (h t*exp (J t)*Q t + h (-t)*exp (J (-t))*Q (-t)) t := by
  convert! (H.flux t).sub ((H.flux (-t)).comp t (hasDerivAt_neg t)) using 1
  ring

theorem den_bound (hs : 0 < s) (hr : ∀ t ∈ Ioc 0 s, Range h Q t) :
    2*s*exp (J (-s)) ≤ den J s := by
  have hc : Continuous J := continuous_iff_continuousAt.mpr fun t => (H.prim t).continuousAt
  have hv : 2*s ≤ J s-J (-s) := by
    let f (t : ℝ) := J t-J (-t)-2*t
    have hm : f 0 ≤ f s := by
      apply compare_on hs (by unfold f; fun_prop)
      intro t ht
      refine ⟨_,((H.prim t).sub ((H.prim (-t)).comp t (hasDerivAt_neg t))).sub
        (hasDerivAt_const_mul 2),?_⟩
      have ht' := hr t (Ioo_subset_Ioc_self ht)
      linarith [ht'.right.1,ht'.left.1]
    simp only [f,neg_zero] at hm
    linarith
  have ha := mul_le_mul_of_nonneg_right ((add_le_add_left hv 1).trans
    (Real.add_one_le_exp (J s-J (-s)))) (exp_pos (J (-s))).le
  rw [← Real.exp_add,sub_add_cancel] at ha
  unfold den
  linarith

theorem den_pos (hs : 0 < s) (hr : ∀ t ∈ Ioc 0 s, Range h Q t) : 0 < den J s :=
  lt_of_lt_of_le (by positivity) (H.den_bound hs hr)

theorem lower (hA : 0 < A) (hr : ∀ s ∈ Ioc 0 A, Range h Q s)
    (hb : ∀ s ∈ Ioc 0 A, B ≤ localMean h Q s) :
    B + A^2/10 ≤ endpoint J N A := by
  have hc : Continuous (num N) := continuous_iff_continuousAt.mpr fun t =>
    (H.num_deriv t).continuousAt
  have hd : Continuous (den J) := continuous_iff_continuousAt.mpr fun t =>
    (H.den_deriv t).continuousAt
  let f (s : ℝ) := num N s - (B + s^2/10) * den J s
  have hm : f 0 ≤ f A := by
    apply compare_on hA (by unfold f; fun_prop)
    intro s hs
    have ht := Ioo_subset_Ioc_self hs
    have hx := hr s ht
    have he := H.den_bound hs.1 (fun t hh => hr t (Ioc_subset_Ioc_right hs.2.le hh))
    have hf : HasDerivAt (fun s : ℝ => B + s^2/10) (2*s/10) s := by
      convert (((hasDerivAt_id' s).pow 2).div_const 10).const_add B using 1
      simp
    refine ⟨_,(H.num_deriv s).sub (hf.mul (H.den_deriv s)),sub_nonneg.mpr ?_⟩
    exact compare_rate hx.right hx.left hx.size (exp_pos _) (exp_pos _) he hx.gap (hb s ht)
  rw [endpoint,le_div_iff₀ (H.den_pos hA hr)]
  simpa [f,num,den,sub_nonneg] using hm

end Basis
end KineticCanards.Variance
