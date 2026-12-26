module
public import Solution.Observables

/-! Couplings on a common probability space and the perturbation from (1.2). -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KineticCanards

section CommonSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F G : Ω → Plane}

/-- The joint law of a square-integrable pair of observables. -/
def lawOf [IsProbabilityMeasure P] (hF : MemLp F 2 P) : Law :=
  ⟨P.map F, inferInstance, (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    hF.aestronglyMeasurable.aemeasurable).mpr hF⟩

theorem w₂_map_le (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    {μ ν : Law} (hμ : μ.val = P.map F) (hν : ν.val = P.map G) :
    ENNReal.ofReal (W₂ μ ν) ≤ eLpNorm (fun ω => edist (F ω) (G ω)) 2 P := by
  rw [w₂_enndist, hμ, hν, ← transportCost_map hF hG]
  exact wassersteinEDist_le_of_isCoupling (Measure.isCoupling_map_prodMk hF hG)

theorem w₂_lawOf_le [IsProbabilityMeasure P] (hF : MemLp F 2 P) (hG : MemLp G 2 P) :
    W₂ (lawOf hF) (lawOf hG) ≤ (eLpNorm (F - G) 2 P).toReal := by
  have h := w₂_map_le hF.aestronglyMeasurable.aemeasurable hG.aestronglyMeasurable.aemeasurable
    (μ := lawOf hF) (ν := lawOf hG) rfl rfl
  simp only [eDist_eq_eNorm_sub, ← Pi.sub_apply,
    eLpNorm_eNorm _ (hF.sub hG).aestronglyMeasurable] at h
  exact le_trans (le_of_eq (ENNReal.toReal_ofReal (w₂_nonneg _ _)).symm)
    (ENNReal.toReal_mono (hF.sub hG).ne h)

end CommonSpace

theorem shift_add (h : ℝ) (p : Plane) : shift h p = p + !₂[h,0] := by
  ext i
  fin_cases i <;> simp [shift]

@[fun_prop] theorem shift_continuous (h : ℝ) : Continuous (shift h) := by
  rw [show shift h = fun p : Plane => p + !₂[h,0] from funext (shift_add _)]
  exact continuous_id'.add continuous_const

@[simp] theorem dist_shift (h : ℝ) (p : Plane) : dist (shift h p) p = |h| := by
  rw [shift_add, dist_eq_norm_sub, add_sub_cancel_left, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]

theorem memLp_shift (h : ℝ) (μ : Law) : MemLp (shift h) 2 μ.val := by
  let : IsProbabilityMeasure _ := μ.property.1
  rw [show shift h = id + (fun _ : Plane => (!₂[h,0] : Plane)) from funext (shift_add _)]
  exact μ.property.2.add (memLp_const _)

def shifted (h : ℝ) (μ : Law) : Law :=
  let _ : IsProbabilityMeasure _ := μ.property.1
  lawOf (memLp_shift h μ)

@[simp] theorem shifted_val (h : ℝ) (μ : Law) :
    (shifted h μ).val = μ.val.map (shift h) := rfl

@[simp] theorem recovery_shifted (h : ℝ) (μ : Law) :
    recovery (shifted h μ) = recovery μ := by
  rw [recovery, shifted_val, Measure.map_map (coordinate_lipschitz 1).continuous.measurable
    (shift_continuous h).measurable]
  rfl

@[simp] theorem y_shifted (h : ℝ) (μ : Law) : y (shifted h μ) = y μ := by
  rw [← recovery_mean, recovery_shifted, recovery_mean]

@[simp] theorem x_shifted (h : ℝ) (μ : Law) : x (shifted h μ) = x μ + h := by
  let : IsProbabilityMeasure _ := μ.property.1
  rw [x, shifted_val, integral_map (shift_continuous h).measurable.aemeasurable
    (coordinate_lipschitz 0).continuous.measurable.aestronglyMeasurable]
  change (∫ p, p 0 + h ∂μ.val) = _
  rw [integral_add (coordinate_integrable μ 0) (integrable_const _), integral_const]
  simp [x]

theorem w₂_shifted (h : ℝ) (μ : Law) : W₂ (shifted h μ) μ = |h| := by
  let : IsProbabilityMeasure _ := μ.property.1
  apply le_antisymm
  · apply (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp
    have H := w₂_map_le (shift_continuous h).measurable.aemeasurable
      measurable_id.aemeasurable (shifted_val h μ) (ν := μ) Measure.map_id.symm
    simpa [edist_dist, eLpNorm_const _ (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (IsProbabilityMeasure.ne_zero μ.val)] using H
  · simpa using x_bound (shifted h μ) μ

end KineticCanards
