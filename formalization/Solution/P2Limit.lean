module
public import Solution.Generator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Passing to limits under the law and in time using only the prescribed P₂ moment. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace KineticCanards

theorem norm_sq_integrable (μ : Law) : Integrable (fun p => ‖p‖ ^ 2) μ.val :=
  (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mp μ.property.2

theorem moment_sq (μ : Law) :
    (∫ p, ‖p‖ ^ 2 ∂μ.val) = dist (asP2 μ) (WassersteinLp.dirac (p := 2) 0) ^ 2 := by
  let : IsProbabilityMeasure _ := μ.property.1
  rw [WassersteinLp.dist_def, asP2_measure,WassersteinLp.toMeasure_dirac,
    wassersteinEDist_dirac, moment_at_zero, μ.property.2.eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, id_eq, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact (Real.sq_sqrt (integral_nonneg (fun p => sq_nonneg _))).symm

def envelope (p : Plane) := 1 + ‖p‖ ^ 2

theorem one_le_envelope (p : Plane) : 1 ≤ envelope p := le_add_of_nonneg_right (sq_nonneg _)

theorem norm_le_envelope (p : Plane) : ‖p‖ ≤ envelope p := by
  unfold envelope
  nlinarith [sq_nonneg (‖p‖-1)]

theorem coord_le_envelope (p : Plane) (i : Fin 2) : |p i| ≤ envelope p :=
  (show ‖p i‖ ≤ ‖p‖ from p.norm_apply_le i).trans (norm_le_envelope p)

theorem envelope_integrable (μ : Law) : Integrable envelope μ.val := by
  let : IsProbabilityMeasure _ := μ.property.1
  exact (integrable_const _).add (norm_sq_integrable μ)

theorem lawContinuous.moment {I : Set ℝ} {μ : ℝ → Law} (hc : lawContinuous I μ) :
    ContinuousOn (fun t => ∫ p, envelope p ∂(μ t).val) I := by
  have hd := (continuous_id'.dist (continuous_const
    (y := WassersteinLp.dirac (p := 2) (0 : Plane)))).comp_continuousOn
      (lawContinuous_iff.mp hc)
  refine ((continuousOn_const (c := (1:ℝ))).add (hd.pow 2)).congr ?_
  intro t _
  let : IsProbabilityMeasure _ := (μ t).property.1
  simp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply, envelope]
  rw [integral_add (integrable_const _) (norm_sq_integrable _),moment_sq,integral_const]
  simp

theorem limit_expectation (μ : Law) {V : ℕ → Plane → ℝ} {v : Plane → ℝ}
    (hm : ∀ n, Continuous (V n)) {C : ℝ} (hb : ∀ n p, |V n p| ≤ C * envelope p)
    (hv : ∀ p, ∀ᶠ n in atTop, V n p = v p) :
    Tendsto (fun n => ∫ p, V n p ∂μ.val) atTop (𝓝 (∫ p, v p ∂μ.val)) :=
  tendsto_integral_of_dominated_convergence (fun p => C * envelope p)
    (fun n => (hm n).aestronglyMeasurable) ((envelope_integrable μ).const_mul _)
    (fun n => ae_of_all _ (hb n)) (ae_of_all _ fun p => EventuallyEq.tendsto (hv p))

/-- Use one common dominator for each compact time interval. The resulting
measurability statement permits a second, independent truncation limit. -/
theorem EvolvesOn.limit {I : Set ℝ} (hI : TimeDomain I) {A B : ℕ → ℝ → ℝ}
    {a b : ℝ → ℝ} (he : ∀ n, EvolvesOn I (A n) (B n))
    (ha : ∀ t ∈ I, Tendsto (fun n => A n t) atTop (𝓝 (a t)))
    (hb : ∀ t ∈ I, Tendsto (fun n => B n t) atTop (𝓝 (b t)))
    (hm : ∀ n, AEStronglyMeasurable (B n) (volume.restrict I))
    {W : ℝ → ℝ} (hc : ContinuousOn W I) (hw : ∀ n t, t ∈ I → ‖B n t‖ ≤ W t) :
    EvolvesOn I a b ∧ AEStronglyMeasurable b (volume.restrict I) := by
  refine ⟨?_,aestronglyMeasurable_of_tendsto_ae atTop hm
    (ae_restrict_of_forall_mem hI.closed.measurableSet hb)⟩
  intro s hs t ht
  have hsub := hI.interval.uIcc_subset hs ht
  have hsub' := uIoc_subset_uIcc.trans hsub
  have hlim : Tendsto (fun n => ∫ r in s..t, B n r) atTop (𝓝 (∫ r in s..t, b r)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence W
      (Eventually.of_forall fun n => (hm n).mono_measure (Measure.restrict_mono hsub' le_rfl))
      (Eventually.of_forall fun n => ae_of_all _ fun r hr => hw n r (hsub' hr))
      (hc.mono hsub).intervalIntegrable (ae_of_all _ fun r hr => hb r (hsub' hr))
  exact tendsto_nhds_unique (((ha t ht).sub (ha s hs)).congr'
    (Eventually.of_forall fun n => he n s hs t ht)) hlim

theorem EvolvesOn.expectation_limit {I : Set ℝ} (hI : TimeDomain I)
    {μ : ℝ → Law} (hc : lawContinuous I μ) {A : ℕ → ℝ → ℝ} {a : ℝ → ℝ}
    {V : ℕ → ℝ → Plane → ℝ} {v : ℝ → Plane → ℝ}
    (he : ∀ n, EvolvesOn I (A n) (fun t => ∫ p, V n t p ∂(μ t).val))
    (ha : ∀ t ∈ I, Tendsto (fun n => A n t) atTop (𝓝 (a t)))
    (hm : ∀ n, AEStronglyMeasurable (fun t => ∫ p, V n t p ∂(μ t).val) (volume.restrict I))
    (hV : ∀ n t, Continuous (V n t)) {C : ℝ → ℝ} (hC : ContinuousOn C I)
    (hw : ∀ n t p, |V n t p| ≤ C t * envelope p)
    (hv : ∀ t p, ∀ᶠ n in atTop, V n t p = v t p) :
    EvolvesOn I a (fun t => ∫ p, v t p ∂(μ t).val) ∧
      AEStronglyMeasurable (fun t => ∫ p, v t p ∂(μ t).val) (volume.restrict I) := by
  apply EvolvesOn.limit hI he ha _ hm (hC.mul hc.moment)
  · intro n t _
    have h := norm_integral_le_of_norm_le ((envelope_integrable (μ t)).const_mul (C t))
      (f := V n t) (ae_of_all _ (hw n t))
    rwa [integral_const_mul] at h
  · intro t _
    exact limit_expectation (μ t) (fun n => hV n t) (fun n => hw n t) (hv t)

end KineticCanards
