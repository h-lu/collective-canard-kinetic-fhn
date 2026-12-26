module
public import Solution.DualEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Uniqueness among all distributional solutions of the prescribed-input
problem follows by duality. The fixed-point argument can then be applied
to the actual nonlinear equation in the frozen statement.
-/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace KineticCanards

namespace Dual
theorem mask_limit (q : Law) {V : Plane → ℝ} (hv : Test V) :
    Tendsto (fun n => ∫ p, mask n V p ∂q.val) atTop (𝓝 (∫ p, V p ∂q.val)) := by
  obtain ⟨C,hC,hb⟩ := hv.sup_bound
  refine limit_expectation q (C := C) (fun n => (mask_test n hv.smooth).cont) ?_ ?_
  · intro n p
    rw [mask,abs_mul]
    exact ((mul_le_of_le_one_right (abs_nonneg _) (window_le n p)).trans (hb p)).trans
      (le_mul_of_one_le_right hC (one_le_envelope p))
  · intro p
    filter_upwards [window_eventually p] with n hn
    rw [mask,hn,mul_one]

variable {K b a ε D T : ℝ} {m : ℝ → ℝ} {μ ν : ℝ → Law}

theorem observable_eq (h : Driven.Range K b ε) (hD : 0 ≤ D) (hm : Continuous m)
    (hμ : LinearFP K b a ε D m (Ici 0) μ) (hν : LinearFP K b a ε D m (Ici 0) ν)
    (h₀ : μ 0 = ν 0) (hT : 0 ≤ T) {V : Plane → ℝ} (hv : Test V) :
    (∫ p, V p ∂(μ T).val) = ∫ p, V p ∂(ν T).val := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hm.continuousOn
  simp only [Real.norm_eq_abs] at hM
  obtain ⟨B,hB⟩ := jet_of_test 3 hv
  have hi := ((mask_limit (μ T) hv).sub (mask_limit (ν T) hv)).abs
  have hj := (loss_limit hμ.cont hν.cont hT K b a ε D M).const_mul (exp T * B)
  have hk := le_of_tendsto_of_tendsto' hi hj
    (fun n => dual_tail h hD hm hμ hν h₀ n hT hM hB)
  simpa [sub_eq_zero] using hk
end Dual

variable {K b a ε D : ℝ} {m : ℝ → ℝ} {μ ν : ℝ → Law}

theorem LinearFP.unique (h : Driven.Range K b ε) (hD : 0 ≤ D) (hm : Continuous m)
    (hμ : LinearFP K b a ε D m (Ici 0) μ) (hν : LinearFP K b a ε D m (Ici 0) ν)
    (h₀ : μ 0 = ν 0) : EqOn μ ν (Ici 0) := by
  intro T hT
  let _ := (μ T).property.1
  let _ := (ν T).property.1
  apply Subtype.ext
  exact measure_ext_smooth (fun _ hv => Dual.observable_eq h hD hm hμ hν h₀ hT hv)

namespace Driven

theorem represented (h : Range K b ε) (hD : 0 ≤ D) (m : Signal)
    (hf : LinearFP K b a ε D m (Ici 0) ν) (q : Law) (h₀ : ν 0 = q) :
    EqOn ν (evolution h a hD m q) (Ici 0) :=
  LinearFP.unique h hD m.continuous hf (evolution_linear h a hD m q)
    (h₀.trans (evolution_zero _ _ _ _ _).symm)

theorem nonlinear_unique (h : Range K b ε) (hD : 0 ≤ D)
    (hf : FP K b a ε D (Ici 0) ν) (q : Law) (h₀ : ν 0 = q) :
    EqOn ν (processLaw h a hD q) (Ici 0) := by
  obtain ⟨g,hg,he⟩ := (TimeDomain.forward 0).extend hf.1.meanX
  let m : Signal := ⟨g,hg⟩
  have hm : ∀ t ≥ 0, x (ν t) = m t := fun _ ht => (he ht).symm
  exact assignment_unique h a hD q hm (represented h hD m
    (hf.linear (TimeDomain.forward 0) hm) q h₀)

theorem well_posed (h : Range K b ε) (a : ℝ) (hD : 0 ≤ D) :
    wellPosed K b a ε D := by
  intro q
  exact ⟨processLaw h a hD q,process_zero h a hD q,process_fp h a hD q,
    fun _ h₀ hf => nonlinear_unique h hD hf q h₀⟩

end Driven

theorem kinetic_well_posed (hK : 128 ≤ K) (hb : 0 ≤ b) (a : ℝ)
    (hε : ε ∈ Icc 0 1) (hD : 0 ≤ D) : wellPosed K b a ε D :=
  Driven.well_posed ⟨hK,hb,hε⟩ a hD

theorem kinetic_fast_flow (hK : 128 ≤ K) (hb : 0 ≤ b) (a : ℝ)
    (hD : 0 ≤ D) : fastFlow K b a D :=
  fastFlow_iff.mpr (kinetic_well_posed hK hb a ⟨le_rfl,zero_le_one⟩ hD)

end KineticCanards
