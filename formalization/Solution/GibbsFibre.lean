module
public import Solution.GibbsSample

/-! Exact conditional distributions over arbitrary recovery marginals. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace KineticCanards

theorem law_rectangle_ext {μ ν : Law} (h : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
    μ.val {p | p 0 ∈ A ∧ p 1 ∈ B} = ν.val {p | p 0 ∈ A ∧ p 1 ∈ B}) : μ = ν := by
  let : IsProbabilityMeasure _ := μ.property.1
  let T := fun p : Plane => (p 0,p 1)
  let U := fun p : ℝ × ℝ => point p.1 p.2
  have ht : Measurable T := (coordinate_lipschitz 0).continuous.measurable.prodMk
    (coordinate_lipschitz 1).continuous.measurable
  have he : μ.val.map T = ν.val.map T := by
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_apply ht (hA.prod hB),Measure.map_apply ht (hA.prod hB)]
    exact h A B hA hB
  have hu : Measurable U := point_continuous.measurable
  have he' := congrArg (Measure.map U) he
  rw [Measure.map_map hu ht, Measure.map_map hu ht, show U ∘ T = id from funext point_eta,
    Measure.map_id,Measure.map_id] at he'
  exact Subtype.ext he'

namespace Gibbs
variable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (m : ℝ)
    {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ)
include hK hd

theorem joint_integral {g : Plane → ℝ} (hm : Measurable g)
    (hi : Integrable g (joint hK hd m hζ).val) :
    (∫ p, g p ∂(joint hK hd m hζ).val) =
      ∫ w, ∫ v, g (point v w) ∂(voltage K D m w) ∂ζ := by
  have hs := sample_measurable hK hd m
  rw [joint_val] at hi ⊢
  rw [integral_map hs.aemeasurable hm.aestronglyMeasurable]
  exact (integral_prod _ (hi.comp_measurable hs)).trans
    (integral_congr_ae (ae_of_all _ fun w => quantile_integral hK hd m w
      (fun v => g (point v w)) (hm.comp (point_continuous.measurable.comp
        (measurable_id.prodMk measurable_const)))))

theorem joint_mean : x (joint hK hd m hζ) = ∫ w, response K D m w ∂ζ :=
  joint_integral hK hd m hζ (coordinate_lipschitz 0).continuous.measurable
    (coordinate_integrable _ _)

include hζ in
theorem response_integrable : Integrable (response K D m) ζ := by
  have hi := ((quantile_memLp_prod hK hd m hζ).integrable Fact.out).integral_prod_left
  refine hi.congr (ae_of_all _ fun w => ?_)
  exact quantile_integral hK hd m w id measurable_id

theorem joint_rectangle (A B : Set ℝ) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (joint hK hd m hζ).val {p | p 0 ∈ A ∧ p 1 ∈ B} =
    ∫⁻ w in B, ENNReal.ofReal ((∫ v in A, weight K D m w v) / Z K D m w) ∂ζ := by
  have hs := sample_measurable hK hd m
  have hr : MeasurableSet {p : Plane | p 0 ∈ A ∧ p 1 ∈ B} :=
    ((coordinate_lipschitz 0).continuous.measurable ha).inter
      ((coordinate_lipschitz 1).continuous.measurable hb)
  rw [joint_val,Measure.map_apply hs hr,Measure.prod_apply (hs hr),
    ← lintegral_indicator hb]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ B
  · rw [indicator_of_mem hw, ← voltage_apply hK hd _ _ ha,← quantile_law hK hd,
      Measure.map_apply (quantile_measurable_right hK hd _ _) ha]
    congr 1
    ext u
    simp [hw]
  · rw [indicator_of_notMem hw]
    convert! measure_empty (μ := unit) using 2
    ext u
    simp [hw]

/-- The self-consistency equation in the actual marginal. -/
def fixedMean (K D m : ℝ) (ζ : Measure ℝ) : Prop := (∫ w, response K D m w ∂ζ) = m

theorem joint_fixed (h : fixedMean K D m ζ) : x (joint hK hd m hζ) = m :=
  (joint_mean hK hd m hζ).trans h

theorem joint_conditional (h : fixedMean K D m ζ) :
    conditionalGibbs K D (joint hK hd m hζ) := by
  unfold conditionalGibbs
  rw [joint_fixed hK hd m hζ h,joint_recovery]
  exact ⟨fun w => ⟨weight_integrable hK hd m w,Z_pos hK hd m w⟩,
    fun A B ha hb => ⟨(weight_integral_measurable K D m A).div (Z_measurable K D m),
      joint_rectangle hK hd m hζ A B ha hb⟩⟩

theorem fixed_dirac {w : ℝ} : fixedMean K D m (Measure.dirac w) ↔ w = Tilt.graph K D m := by
  rw [fixedMean,integral_dirac,response_graph hK hd]

theorem identify {q : Law} (hr : recovery q = ζ) (hg : conditionalGibbs K D q) :
    q = joint hK hd (x q) hζ := by
  apply law_rectangle_ext
  intro A B hA hB
  have h := (hg.2 A B hA hB).2
  rw [hr] at h
  exact h.trans (joint_rectangle hK hd _ hζ A B hA hB).symm

theorem fixed_of_conditional {q : Law} (hg : conditionalGibbs K D q) :
    fixedMean K D (x q) (recovery q) := by
  let : IsProbabilityMeasure _ := recovery_probability q
  have h := identify hK hd (recovery_memLp q) rfl hg
  exact (joint_mean hK hd (x q) (recovery_memLp q)).symm.trans (congrArg x h.symm)

end Gibbs
end KineticCanards
