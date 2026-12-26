module

public import Solution.Vertical
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
Every distributional solution preserves the entire recovery law when ε=0.
No regularity of the initial measure and no solution representation are used.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace KineticCanards

theorem measure_ext_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : E → ℝ, Test f → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  let ξ := μ + ν
  have hm : μ ≪ ξ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hn : ν ≪ ξ := (Measure.le_add_left le_rfl).absolutelyContinuous
  have h₁ := (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := ξ)).locallyIntegrable
  have h₂ := (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := ξ)).locallyIntegrable
  have he : ∀ᵐ x ∂ξ, (μ.rnDeriv ξ x).toReal = (ν.rnDeriv ξ x).toReal := by
    apply ae_eq_of_integral_contDiff_smul_eq h₁ h₂
    intro f hf hc
    have htest := h f ⟨hf,hc⟩
    rw [← integral_rnDeriv_smul (f := f) hm, ← integral_rnDeriv_smul (f := f) hn] at htest
    simpa only [smul_eq_mul,mul_comm] using htest
  have hg : μ.rnDeriv ξ =ᵐ[ξ] ν.rnDeriv ξ := by
    filter_upwards [he,μ.rnDeriv_lt_top ξ,ν.rnDeriv_lt_top ξ] with x hx hm' hn'
    exact (ENNReal.toReal_eq_toReal_iff' hm'.ne hn'.ne).mp hx
  exact (μ.withDensity_rnDeriv_eq ξ hm).symm.trans
    ((withDensity_congr_ae hg).trans (ν.withDensity_rnDeriv_eq ξ hn))

theorem FP.recovery_eq {K b a D : ℝ} {I : Set ℝ} {μ : ℝ → Law}
    (hfp : FP K b a 0 D I μ) (hI : TimeDomain I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    recovery (μ t) = recovery (μ s) := by
  let : IsProbabilityMeasure _ := recovery_probability (μ t)
  let : IsProbabilityMeasure _ := recovery_probability (μ s)
  apply measure_ext_smooth
  intro f hf
  have h := (hfp.vertical hI hf).1 s hs t ht
  rw [recovery,recovery,integral_map (coordinate_lipschitz 1).continuous.measurable.aemeasurable
    hf.cont.aestronglyMeasurable,
    integral_map (coordinate_lipschitz 1).continuous.measurable.aemeasurable
    hf.cont.aestronglyMeasurable]
  simpa [recoveryDrift,sub_eq_zero] using h

theorem fastFlow_iff {K b a D : ℝ} : fastFlow K b a D ↔ wellPosed K b a 0 D :=
  ⟨And.left,fun h => ⟨h,fun _ hfp _ ht =>
    hfp.recovery_eq (.forward 0) (mem_Ici.mpr le_rfl) ht⟩⟩

end KineticCanards
