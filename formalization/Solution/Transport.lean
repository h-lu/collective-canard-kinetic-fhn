module

public import Statement
public import Solution.Wasserstein.Complete

/-! The exact infimum in the question and the complete metric on probability laws. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace KineticCanards

theorem coupling_iff (μ ν : Law) (π : Measure (Plane × Plane)) :
    π ∈ couplings μ ν ↔ π.IsCoupling μ.val ν.val := by
  let : IsProbabilityMeasure _ := μ.property.1
  exact ⟨fun h => ⟨h.2.1,h.2.2⟩, fun h => ⟨h.isProbabilityMeasure,h.fst_eq,h.snd_eq⟩⟩

theorem couplings_nonempty (μ ν : Law) : (couplings μ ν).Nonempty := by
  let : IsProbabilityMeasure _ := μ.property.1
  let : IsProbabilityMeasure _ := ν.property.1
  exact ⟨_, (coupling_iff _ _ _).mpr (.prod μ.val ν.val)⟩

theorem cost_root (π : Measure (Plane × Plane)) :
    transportCost 2 π = cost π ^ (1/2 : ℝ) := by
  rw [transportCost, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
    (by simp) measurable_edist.aestronglyMeasurable, cost]
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self, ENNReal.rpow_two, edist_dist,
    dist_eq_norm_sub, ENNReal.ofReal_pow (norm_nonneg _)]

theorem moment_at_zero (μ : Measure Plane) :
    eLpNorm (fun v => edist v (0 : Plane)) 2 μ = eLpNorm id 2 μ := by
  simp only [eDist_eq_eNorm_sub, sub_zero]
  exact eLpNorm_eNorm id measurable_id.aestronglyMeasurable

theorem cost_lt_top {μ ν : Law} {π : Measure (Plane × Plane)} (hp : π ∈ couplings μ ν) :
    cost π < ∞ := by
  have H := transportCost_le_of_moments (p := 2) Fact.out ((coupling_iff _ _ _).mp hp) 0
  rw [moment_at_zero, moment_at_zero, cost_root] at H
  have H' := H.trans_lt (ENNReal.add_lt_top.mpr ⟨μ.property.2,ν.property.2⟩)
  by_contra! h
  rw [top_le_iff.mp h, ENNReal.top_rpow_of_pos (by norm_num)] at H'
  exact lt_irrefl _ H'

theorem sInf_cost (μ ν : Law) : sInf (cost '' couplings μ ν) =
    ⨅ π : {π : Measure (Plane × Plane) // π.IsCoupling μ.val ν.val}, cost π.val := by
  apply le_antisymm
  · exact le_iInf fun π => sInf_le ⟨_,(coupling_iff _ _ _).mpr π.property,rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨π,hπ,rfl⟩
    exact iInf_le _ (⟨π,(coupling_iff _ _ _).mp hπ⟩ :
      {π : Measure (Plane × Plane) // π.IsCoupling μ.val ν.val})

theorem w₂_eq (μ ν : Law) : W₂ μ ν = (wassersteinEDist 2 μ.val ν.val).toReal := by
  rw [W₂, Real.sqrt_eq_rpow, ENNReal.toReal_rpow, sInf_cost,
    ENNReal.iInf_rpow_of_pos (by norm_num : (0:ℝ) < 1/2), wassersteinEDist]
  simp only [cost_root]

def asProbability (μ : Law) : ProbabilityMeasure Plane := ⟨μ.val, μ.property.1⟩

def liftP2 (μ : Law) : WassersteinLp 2 Plane :=
  WassersteinLp.ofFiniteMoment (Wasserstein.ofProbabilityMeasure (asProbability μ))
    (a := 0) (by
      rw [moment_at_zero, Wasserstein.toMeasure, Wasserstein.toProbabilityMeasure_ofProbabilityMeasure]
      exact μ.property.2)

theorem liftP2_measure (μ : Law) : (liftP2 μ).toMeasure = μ.val := by
  simp only [WassersteinLp.toMeasure, liftP2, WassersteinLp.ofFiniteMoment_val, Wasserstein.toMeasure,
    Wasserstein.toProbabilityMeasure_ofProbabilityMeasure]
  rfl

/-- The same measures, with the Wasserstein topology. This does not impose the
weak topology of probability measures on the frozen subtype. -/
def asP2 : Law ≃ WassersteinLp 2 Plane where
  toFun := liftP2
  invFun ν := ⟨ν.toMeasure, ν.toProbabilityMeasure.property, by
    unfold MemLp
    rw [← moment_at_zero]
    exact WassersteinLp.eLpNorm_edist_lt_top ν 0⟩
  left_inv μ := Subtype.ext (liftP2_measure μ)
  right_inv ν := WassersteinLp.ext (liftP2_measure _)

@[simp] theorem asP2_measure (μ : Law) : (asP2 μ).toMeasure = μ.val := liftP2_measure μ

theorem w₂_dist (μ ν : Law) : W₂ μ ν = dist (asP2 μ) (asP2 ν) := by
  rw [w₂_eq, WassersteinLp.dist_def, asP2_measure, asP2_measure]

theorem w₂_enndist (μ ν : Law) : ENNReal.ofReal (W₂ μ ν) =
    wassersteinEDist 2 μ.val ν.val := by
  rw [w₂_dist, ← edist_dist, WassersteinLp.edist_def, asP2_measure, asP2_measure]

theorem w₂_nonneg (μ ν : Law) : 0 ≤ W₂ μ ν := Real.sqrt_nonneg _

@[simp] theorem w₂_eq_zero {μ ν : Law} : W₂ μ ν = 0 ↔ μ = ν := by
  rw [w₂_dist, dist_eq_zero, asP2.injective.eq_iff]

@[simp] theorem w₂_self (μ : Law) : W₂ μ μ = 0 := w₂_eq_zero.mpr rfl

theorem w₂_comm (μ ν : Law) : W₂ μ ν = W₂ ν μ := by
  rw [w₂_dist, w₂_dist, dist_comm]

theorem w₂_triangle (μ ν σ : Law) : W₂ μ σ ≤ W₂ μ ν + W₂ ν σ := by
  simp only [w₂_dist]
  exact dist_triangle _ _ _

theorem lawContinuous_iff {I : Set ℝ} {μ : ℝ → Law} :
    lawContinuous I μ ↔ ContinuousOn (asP2 ∘ μ) I := by
  simp only [lawContinuous, ContinuousOn, Metric.continuousWithinAt_iff, Real.dist_eq,
    Function.comp_apply, w₂_dist]

theorem w₂_complete {μ : ℕ → Law} (hμ : CauchySeq (asP2 ∘ μ)) :
    ∃ q : Law, Tendsto (fun n => W₂ (μ n) q) atTop (𝓝 0) := by
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete hμ
  refine ⟨asP2.symm q, ?_⟩
  simp only [w₂_dist, Equiv.apply_symm_apply]
  exact tendsto_iff_dist_tendsto_zero.mp hq

end KineticCanards
