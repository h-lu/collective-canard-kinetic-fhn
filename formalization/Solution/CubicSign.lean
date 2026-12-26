module
public import Solution.PairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Strict quadratic separation and its expression in the derivative of the returning variance. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}


variable {h Q J N : ℝ → ℝ}

def Cubic (K b : ℝ) (h Q : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ u l, Pair u l s ∧ h s = rate K b u s ∧ h (-s) = rate K b (-l) (-s) ∧
    Q s = target K b (j u) ∧ Q (-s) = target K b (j (-l))

theorem Cubic.range (H : Cubic K b h Q s) (hK : 128 ≤ K) (hb : 49/100 < b ∧ b < 1/2) :
    Range h Q s := by
  obtain ⟨u,l,he,h₁,h₂,h₃,h₄⟩ := H
  refine ⟨⟨he.pos,he.size⟩,h₁.symm ▸ (he.rates hK hb).1,h₂.symm ▸ (he.rates hK hb).2,?_⟩
  rw [h₃,h₄]
  exact (he.target_gap hK hb.1).1

theorem Basis.separation (H : Basis h Q J N) (hK : 128 ≤ K) (hb : 49/100 < b ∧ b < 1/2)
    (hA : 0 < A) (hc : ∀ t ∈ Ioc 0 A, Cubic K b h Q t) :
    A^2/100 ≤ endpoint J N A - localMean h Q A := by
  obtain ⟨u,l,hp,h₁,h₂,h₃,h₄⟩ := hc A (right_mem_Ioc.mpr hA)
  have hh : localMean h Q A - baseline K b u l ≤ 9/100*A^2 := by
    rw [localMean,h₁,h₂,h₃,h₄]
    exact (hp.endpoint hK hb).2
  have hl : ∀ s ∈ Ioc 0 A, baseline K b u l ≤ localMean h Q s := by
    intro s hs
    obtain ⟨v,w,hq,h₅,h₆,h₇,h₈⟩ := hc s hs
    rw [localMean,h₅,h₆,h₇,h₈]
    exact (hq.baseline_anti hp hK hb hs.2).trans (sub_nonneg.mp (hq.endpoint hK hb).1)
  linarith [H.lower hA (fun t ht => (hc t ht).range hK hb) hl]

def crossing (J N : ℝ → ℝ) (s : ℝ) := exp (J (-s))*endpoint J N s - N (-s)

theorem derivative_identity {p q a c x y w : ℝ} (ha : 0 < a) (hc : 0 < c) (he : 0 < p-q) :
    (p-q)*((-c*q)*w + q*((a*p*x+c*q*y-w*(a*p+c*q))/(p-q))+c*q*y) =
      p*q*(a+c)*(pairMean a c x y-w) := by
  have hh := pairMean_eq (x := x) (y := y) ha hc
  rw [show p*q*(a+c)*(pairMean a c x y-w) = p*q*(pairMean a c x y*(a+c)-w*(a+c))
    by ring,hh]
  field_simp
  ring

theorem Basis.crossing_deriv (H : Basis h Q J N) (ha : 0 < h s) (hc : 0 < h (-s))
    (he : 0 < den J s) :
    HasDerivAt (crossing J N) (exp (J s)*exp (J (-s))*(h s+h (-s))*
      (localMean h Q s-endpoint J N s)/den J s) s := by
  have hd : HasDerivAt (endpoint J N)
      ((h s*exp (J s)*Q s + h (-s)*exp (J (-s))*Q (-s) -
        endpoint J N s * (h s * exp (J s) + h (-s) * exp (J (-s))))/den J s) s := by
    convert! (H.num_deriv s).div (H.den_deriv s) he.ne' using 1
    unfold endpoint
    field_simp
  have ht : HasDerivAt (fun t => exp (J (-t))) (-h (-s)*exp (J (-s))) s := by
    convert! ((H.prim (-s)).comp s (hasDerivAt_neg s)).exp using 1
    simp only [Function.comp_apply]
    ring
  convert! (ht.mul hd).sub ((H.flux (-s)).comp s (hasDerivAt_neg s)) using 1
  rw [div_eq_iff he.ne',mul_comm _ (den J s)]
  simp only [mul_neg, mul_one, sub_neg_eq_add]
  exact (derivative_identity (p := exp (J s)) (q := exp (J (-s))) ha hc he).symm

end KineticCanards.Variance
