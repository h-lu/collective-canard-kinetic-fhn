module
public import Solution.DriftTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integration of the modulus of the future increment on time strips. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KineticCanards.Driven
open Wiener

def modulusMean (D s t : ℝ) := scale D s t * (∫ z, |z| ∂normal) +
  scale D s t ^ 2 * (∫ z, |z|^2 ∂normal) + scale D s t ^ 3 * (∫ z, |z|^3 ∂normal)

theorem modulusMean_cont (D : ℝ) :
    Continuous (fun z : ℝ × ℝ => modulusMean D z.1 z.2) := by
  unfold modulusMean scale
  fun_prop

@[simp] theorem modulusMean_zero (D s : ℝ) : modulusMean D s s = 0 := by
  simp [modulusMean,scale]

theorem modulusMean_le {D s r t : ℝ} (hD : 0 ≤ D) (hr : r ∈ Icc s t) :
    modulusMean D r t ≤ modulusMean D s t := by
  have ha : scale D r t ≤ scale D s t := by
    unfold scale
    apply Real.sqrt_le_sqrt
    rw [abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg (sub_nonneg.mpr (hr.1.trans hr.2))]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hr.1 t) (by positivity)
  have hn := scale_nonneg D r t
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha (by positivity))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn ha 2) (by positivity)))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn ha 3) (by positivity))

theorem modulus_int (q : Law) {D s t : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun z => modulus (delta D s t z)) (product q) := by
  have hi := delta_int q hD hs ht
  simpa only [pow_one] using! ((hi 1).add (hi 2)).add (hi 3)

theorem modulus_expect (q : Law) {D s t : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ z, modulus (delta D s t z) ∂product q) = modulusMean D s t := by
  have hi := delta_int q hD hs ht
  have he := delta_moment q hD hs ht 1
  have hu := hi 1
  simp only [pow_one] at he hu
  unfold modulus modulusMean
  erw [integral_add (hu.add (hi 2)) (hi 3),integral_add hu (hi 2),he,
    delta_moment q hD hs ht 2,delta_moment q hD hs ht 3]

theorem delta_pair_meas (D t : ℝ) : Measurable (fun z : ℝ × Space => delta D z.1 t z.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun r z => delta D r t z)
    (fun z => continuous_const.sub (noise D z.2).continuous) (fun _ => delta_meas _ _ _)

theorem modulus_pair_int (q : Law) {D s t : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun z : ℝ × Space => modulus (delta D z.1 t z.2))
      ((volume.restrict (Ioc s t)).prod (product q)) := by
  have hm : Continuous modulus := by unfold modulus; fun_prop
  apply (integrable_prod_iff (hm.measurable.comp (delta_pair_meas D t)).aestronglyMeasurable).mpr
  constructor
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
      modulus_int q hD (hs.trans hr.1.le) ht
  · have hc : Continuous (fun r => modulusMean D r t) :=
      (modulusMean_cont D).comp (continuous_id'.prodMk continuous_const)
    apply (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
    dsimp only [Function.comp_apply]
    rw [← modulus_expect q hD (hs.trans hr.1.le) ht]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only
    rw [Real.norm_eq_abs,abs_of_nonneg]
    unfold modulus
    positivity

end KineticCanards.Driven
