module
public import Solution.ScalarGibbs
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! An inverse distribution function for the scalar conditional law. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace KineticCanards.Gibbs

def quantile (K D m w u : ℝ) := Function.invFun (cdf (voltage K D m w)) u

/-- Lebesgue probability on the open unit interval, viewed as a real measure. -/
def unit : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance unit_prob : IsProbabilityMeasure unit := by
  constructor
  simp [unit, Real.volume_Ioo]

theorem unit_mem : ∀ᵐ u ∂unit, u ∈ Ioo (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

variable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (m w : ℝ)
include hK hd

theorem cdf_integral (x : ℝ) :
    cdf (voltage K D m w) x = ∫ v in Iic x, ρ K D m w v := by
  let : IsProbabilityMeasure _ := voltage_prob hK hd m w
  rw [cdf_eq_real, measureReal_def, voltage,withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (ρ_integrable hK hd m w).integrableOn
      (ae_of_all _ fun v => (ρ_pos hK hd m w v).le),
    ENNReal.toReal_ofReal (integral_nonneg (fun v => (ρ_pos hK hd m w v).le))]

theorem cdf_deriv (x : ℝ) :
    HasDerivAt (cdf (voltage K D m w)) (ρ K D m w x) x := by
  have hi := ρ_integrable hK hd m w
  have hc := ρ_continuous K D m w
  have he : ⇑(cdf (voltage K D m w)) =
      fun t => (∫ v in x..t, ρ K D m w v) + ∫ v in Iic x, ρ K D m w v := by
    ext t
    rw [cdf_integral hK hd, ← intervalIntegral.integral_Iic_sub_Iic
      hi.integrableOn hi.integrableOn, sub_add_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable x x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

theorem cdf_strict : StrictMono (cdf (voltage K D m w)) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(cdf_deriv hK hd m w x).deriv]
  exact ρ_pos hK hd _ _ _

theorem cdf_range (x : ℝ) : cdf (voltage K D m w) x ∈ Ioo (0 : ℝ) 1 :=
  ⟨(cdf_nonneg _ (x-1)).trans_lt (cdf_strict hK hd m w (by linarith)),
   (cdf_strict hK hd m w (show x < x+1 by linarith)).trans_le (cdf_le_one _ _)⟩

theorem cdf_quantile {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    cdf (voltage K D m w) (quantile K D m w u) = u := by
  apply Function.invFun_eq
  have hc := continuous_iff_continuousAt.mpr fun x => (cdf_deriv hK hd m w x).continuousAt
  obtain ⟨l,hl⟩ := ((tendsto_cdf_atBot (voltage K D m w)).eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨r,hr⟩ := ((tendsto_cdf_atTop (voltage K D m w)).eventually (lt_mem_nhds hu.2)).exists
  exact intermediate_value_univ l r hc ⟨le_of_lt hl,le_of_lt hr⟩

theorem quantile_le {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (r : ℝ) :
    quantile K D m w u ≤ r ↔ u ≤ cdf (voltage K D m w) r := by
  rw [← (cdf_strict hK hd m w).le_iff_le (a := quantile K D m w u) (b := r),
    cdf_quantile hK hd _ _ hu]

theorem quantile_out {u : ℝ} (hu : u ∉ Ioo (0:ℝ) 1) :
    quantile K D m w u = Classical.arbitrary ℝ := by
  unfold quantile Function.invFun
  rw [dite_eq_right]
  rintro ⟨x,rfl⟩
  exact hu (cdf_range hK hd m w x)

theorem cdf_measurable (r : ℝ) :
    Measurable (fun w => cdf (voltage K D m w) r) := by
  simp_rw [cdf_integral hK hd]
  exact ((ρ_measurable K D m).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Iic r))).measurable

theorem quantile_measurable :
    Measurable (fun p : ℝ × ℝ => quantile K D m p.1 p.2) := by
  apply measurable_of_Iic
  intro r
  let s := (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Ioo 0 1
  have hs : MeasurableSet s := measurable_snd measurableSet_Ioo
  have he : (fun p : ℝ × ℝ => quantile K D m p.1 p.2) ⁻¹' Iic r =
      (s ∩ {p : ℝ × ℝ | p.2 ≤ cdf (voltage K D m p.1) r}) ∪
      (sᶜ ∩ { _p : ℝ × ℝ | Classical.arbitrary ℝ ≤ r }) := by
    ext p
    by_cases h : p.2 ∈ Ioo (0:ℝ) 1
    · simp [s,h,quantile_le hK hd m p.1 h]
    · simp [s,h,quantile_out hK hd m p.1 h]
  rw [he]
  exact (hs.inter (measurableSet_le measurable_snd
    ((cdf_measurable hK hd m r).comp measurable_fst))).union (hs.compl.inter
      (MeasurableSet.const _))

theorem quantile_measurable_right : Measurable (quantile K D m w) := by
  have h : Measurable (Function.uncurry (quantile K D m)) := quantile_measurable hK hd m
  exact h.of_uncurry_left

theorem quantile_law : unit.map (quantile K D m w) = voltage K D m w := by
  let : IsProbabilityMeasure _ := voltage_prob hK hd m w
  have hm := quantile_measurable_right hK hd m w
  apply Measure.ext_of_Iic
  intro r
  obtain ⟨hl,hr⟩ := cdf_range hK hd m w r
  have he : quantile K D m w ⁻¹' Iic r ∩ Ioo 0 1 = Ioc 0 (cdf (voltage K D m w) r) := by
    ext u
    exact ⟨fun h => ⟨h.2.1,(quantile_le hK hd m w h.2 r).mp h.1⟩,
      fun h => ⟨(quantile_le hK hd m w ⟨h.1,h.2.trans_lt hr⟩ r).mpr h.2,h.1,h.2.trans_lt hr⟩⟩
  rw [Measure.map_apply hm measurableSet_Iic,unit,
    Measure.restrict_apply (hm measurableSet_Iic),he,Real.volume_Ioc,sub_zero,ofReal_cdf]

end KineticCanards.Gibbs
