module

public import Solution.Transport

/-! Linear growth observables of a joint law. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace KineticCanards

theorem memLp_lipschitz {E : Type*} [NormedAddCommGroup E] {φ : Plane → E}
    {L : ℝ≥0} (hφ : LipschitzWith L φ) (μ : Law) : MemLp φ 2 μ.val := by
  let : IsProbabilityMeasure _ := μ.property.1
  have h : LipschitzWith L (fun p => φ p - φ 0) := by
    exact LipschitzWith.of_dist_le_mul fun a b => by
      simpa only [dist_sub_right] using hφ.dist_le_mul a b
  have H := (h.comp_memLp (sub_self _) μ.property.2).add (memLp_const (φ 0))
  simpa [Function.comp_def, Pi.add_def] using H

theorem integrable_lipschitz {E : Type*} [NormedAddCommGroup E] {φ : Plane → E}
    {L : ℝ≥0} (hφ : LipschitzWith L φ) (μ : Law) : Integrable φ μ.val := by
  let : IsProbabilityMeasure _ := μ.property.1
  exact (memLp_lipschitz hφ μ).integrable Fact.out

/-- A coupling estimate for expectations, without selecting an optimal plan. -/
theorem observable_bound {φ : Plane → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) (μ ν : Law) :
    |(∫ p, φ p ∂μ.val) - (∫ p, φ p ∂ν.val)| ≤ L * W₂ μ ν := by
  let : IsProbabilityMeasure _ := μ.property.1
  let : IsProbabilityMeasure _ := ν.property.1
  have : Nonempty {π : Measure (Plane × Plane) // π.IsCoupling μ.val ν.val} :=
    ⟨⟨_,.prod _ _⟩⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg L.coe_nonneg (w₂_nonneg μ ν))).mp
  rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal, w₂_enndist,
    wassersteinEDist, ENNReal.mul_iInf (fun h => (ENNReal.coe_ne_top h).elim)]
  apply le_iInf
  rintro ⟨π,hπ⟩
  have h := (coupling_iff _ _ _).mpr hπ
  let : IsProbabilityMeasure _ := h.1
  have h₁ := integrable_lipschitz hφ μ
  have h₂ := integrable_lipschitz hφ ν
  rw [← h.2.1] at h₁
  rw [← h.2.2] at h₂
  change _ ≤ (L : ℝ≥0∞) * transportCost 2 π
  rw [← h.2.1, ← h.2.2,
    integral_map measurable_fst.aemeasurable h₁.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable h₂.aestronglyMeasurable]
  have hsub : (∫ p, φ p.1 ∂π) - (∫ p, φ p.2 ∂π) = ∫ p, φ p.1 - φ p.2 ∂π :=
    (integral_sub (h₁.comp_measurable measurable_fst) (h₂.comp_measurable measurable_snd)).symm
  rw [hsub, ← Real.norm_eq_abs, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc
    _ ≤ ∫⁻ p, L * edist p.1 p.2 ∂π := lintegral_mono fun p => by
      rw [← eDist_eq_eNorm_sub]
      exact hφ.edist_le_mul _ _
    _ = L * eLpNorm (fun p : Plane × Plane => edist p.1 p.2) 1 π := by
      rw [lintegral_const_mul _ measurable_edist,
        eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
      simp only [eNorm_eq_self]
    _ ≤ _ := mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)) _

theorem coordinate_lipschitz (i : Fin 2) : LipschitzWith 1 (fun p : Plane => p i) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro p q
  simpa using (p - q).norm_apply_le i

theorem coordinate_integrable (μ : Law) (i : Fin 2) : Integrable (fun p : Plane => p i) μ.val :=
  integrable_lipschitz (coordinate_lipschitz i) μ

theorem x_bound (μ ν : Law) : |x μ - x ν| ≤ W₂ μ ν := by
  simpa [x] using observable_bound (coordinate_lipschitz 0) μ ν

theorem y_bound (μ ν : Law) : |y μ - y ν| ≤ W₂ μ ν := by
  simpa [y] using observable_bound (coordinate_lipschitz 1) μ ν

theorem lawContinuous.observable {I : Set ℝ} {μ : ℝ → Law} (h : lawContinuous I μ)
    {φ : Plane → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ) :
    ContinuousOn (fun t => ∫ p, φ p ∂(μ t).val) I := by
  have g : LipschitzWith L (fun q => ∫ p, φ p ∂(asP2.symm q).val) := by
    apply LipschitzWith.of_dist_le_mul
    intro q r
    simpa only [Real.dist_eq, w₂_dist, Equiv.apply_symm_apply] using
      observable_bound hφ (asP2.symm q) (asP2.symm r)
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using
    g.continuous.comp_continuousOn (lawContinuous_iff.mp h)

theorem lawContinuous.meanX {I : Set ℝ} {μ : ℝ → Law} (h : lawContinuous I μ) :
    ContinuousOn (fun t => x (μ t)) I := h.observable (coordinate_lipschitz 0)

theorem lawContinuous.meanY {I : Set ℝ} {μ : ℝ → Law} (h : lawContinuous I μ) :
    ContinuousOn (fun t => y (μ t)) I := h.observable (coordinate_lipschitz 1)

theorem recovery_probability (μ : Law) : IsProbabilityMeasure (recovery μ) := by
  let : IsProbabilityMeasure _ := μ.property.1
  unfold recovery
  infer_instance

theorem recovery_memLp (μ : Law) : MemLp id 2 (recovery μ) := by
  apply (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (coordinate_lipschitz 1).continuous.measurable.aemeasurable).mpr
  exact memLp_lipschitz (coordinate_lipschitz 1) μ

theorem recovery_mean (μ : Law) : ∫ w, w ∂(recovery μ) = y μ :=
  integral_map (coordinate_lipschitz 1).continuous.measurable.aemeasurable
    measurable_id.aestronglyMeasurable

end KineticCanards
