module
public import Solution.FirstIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The operator identity in expectation up to an error of smaller order
than the length of the interval. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace KineticCanards

def observable (ν : ℝ → Law) (V : Plane → ℝ) (t : ℝ) := ∫ p, V p ∂(ν t).val

def applied (K b a ε D : ℝ) (m : ℝ → ℝ) (ν : ℝ → Law) (V : Plane → ℝ) (t : ℝ) :=
  observable ν (spatial K b a ε D (m t) V) t

theorem Test.applied_cont {I : Set ℝ} {μ : ℝ → Law} {V : Plane → ℝ}
    (h : Test V) (hc : lawContinuous I μ) {m : ℝ → ℝ} (hm : ContinuousOn m I)
    (K b a ε D : ℝ) : ContinuousOn (applied K b a ε D m μ V) I := by
  have h₀ := h.spatial_test K b a ε D 0
  have hv : Test (dV V) := h.diff _
  refine ((h₀.integral_cont hc).add (((continuousOn_const (c := K)).mul hm).mul
    (hv.integral_cont hc))).congr ?_
  intro t _
  simp only [applied,observable,Pi.add_apply, Pi.mul_apply]
  conv_lhs => enter [2,p]; rw [spatial_split]
  rw [integral_add (h₀.integrable _) ((hv.integrable _).const_mul _), integral_const_mul]

theorem Test.applied_split {V : Plane → ℝ} (h : Test V) (K b a ε D : ℝ) (m : ℝ → ℝ)
    (μ : ℝ → Law) (s : ℝ) : applied K b a ε D m μ V s =
      applied K b a ε 0 m μ V s + D * observable μ (dV (dV V)) s := by
  have hh := h.spatial_test K b a ε 0 (m s)
  have hd : Test (dV (dV V)) := (h.diff _).diff _
  unfold applied observable
  rw [← integral_const_mul,← integral_add (hh.integrable _) ((hd.integrable _).const_mul _)]
  simp [spatial]

namespace Driven
open Wiener
variable {K b ε D : ℝ} (h : Range K b ε) (a : ℝ) (hD : 0 ≤ D) (m : Signal)
  (q : Law) {V : Plane → ℝ} (hv : Test V) {s t : ℝ}

theorem observable_map (hv : Test V) (hs : 0 ≤ s) :
    observable (evolution h a hD m q) V s = ∫ z, V (random h a D m s z) ∂product q := by
  have he := evolution_map h a hD m q hs
  rw [observable,← he.map_eq, integral_map he.measurable.aemeasurable hv.cont.aestronglyMeasurable]

include hv
theorem drift_exact (hs : 0 ≤ s) (hst : s ≤ t) :
    observable (evolution h a hD m q) V t -
      (∫ z, V (shift (delta D s t z) (random h a D m s z)) ∂product q) =
      ∫ r in s..t, ∫ z, moving h a D m V t r z ∂product q := by
  have ht := hs.trans hst
  have hi := hv.comp_int (P := product q) (random_meas h a m D ht)
  have hj := hv.comp_int (P := product q)
    (shift_meas (random_meas h a m D hs) (delta_meas D s t))
  have he := moving_int h a hD m q hv hs ht
  rw [observable_map h a hD m q hv ht,← integral_sub hi hj,intervalIntegral.integral_of_le hst,
    integral_integral_swap he]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le hst]
  exact path_integral h a m (noise D z.2) z.1 hv hs hst

theorem drift_step {M L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ (n : ℝ), |n| ≤ M → ∀ (p : Plane) (k : ℝ),
      |first K b a ε n V p k - spatial K b a ε 0 n V p| ≤ L * modulus k)
    (hm : ∀ r ∈ Icc s t, |m r| ≤ M) (hs : 0 ≤ s) (hst : s ≤ t) :
    |observable (evolution h a hD m q) V t -
      (∫ z, V (shift (delta D s t z) (random h a D m s z)) ∂product q) -
      (∫ r in s..t, applied K b a ε 0 m (evolution h a hD m q) V r)| ≤
      L * modulusMean D s t * (t-s) := by
  have ht := hs.trans hst
  have hi : IntervalIntegrable (fun r => ∫ z, moving h a D m V t r z ∂product q) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (moving_int h a hD m q hv hs ht).integral_prod_left
  have hc := hv.applied_cont (evolution_continuous h a hD m q) m.continuous.continuousOn K b a ε 0
  have hj := (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))).intervalIntegrable_of_Icc
    (μ := volume) hst
  rw [drift_exact h a hD m q hv hs hst,← intervalIntegral.integral_sub hi hj,← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := L*modulusMean D s t) ?_)
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  intro r hr
  rw [uIoc_of_le hst] at hr
  have hr' := Ioc_subset_Icc_self hr
  have hr₀ := hs.trans hr'.1
  rw [Real.norm_eq_abs,applied,observable_map h a hD m q (hv.spatial_test _ _ _ _ _ _) hr₀]
  exact (moving_expect h a hD m q hv hL (hm r hr') hr₀ ht).trans
    (mul_le_mul_of_nonneg_left (modulusMean_le hD hr') hL0)

end Driven
end KineticCanards
