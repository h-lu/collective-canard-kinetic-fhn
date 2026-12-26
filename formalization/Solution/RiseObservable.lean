module
public import Solution.RiseSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer pointwise estimates to the perturbed and unperturbed laws. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Rise
open Gibbs

variable {α : Type*} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {X Y : α → Plane} {ν μ : Law} {f g : Plane → ℝ} {L C : ℝ}

omit [IsProbabilityMeasure P] in
theorem pull_integral (h : MeasurePreserving X P ν.val) (hi : Integrable f ν.val) :
    Integrable (fun z => f (X z)) P ∧ (∫ z, f (X z) ∂P) = ∫ p, f p ∂ν.val := by
  rw [← h.map_eq] at hi ⊢
  exact ⟨hi.comp_measurable h.measurable,(integral_map h.aemeasurable hi.aestronglyMeasurable).symm⟩

theorem compare_observable (hx : MeasurePreserving X P ν.val)
    (hy : MeasurePreserving Y P μ.val) (hi : Integrable f ν.val) (hj : Integrable f μ.val)
    (hg : Integrable g μ.val) (hh : ∀ z, |f (X z) - f (Y z)| ≤ C+L*g (Y z)) :
    |(∫ p, f p ∂ν.val) - ∫ p, f p ∂μ.val| ≤ C+L*∫ p, g p ∂μ.val := by
  obtain ⟨h₁,e₁⟩ := pull_integral hx hi
  obtain ⟨h₂,e₂⟩ := pull_integral hy hj
  obtain ⟨h₃,e₃⟩ := pull_integral hy hg
  rw [← e₁,← e₂,← e₃,← integral_sub h₁ h₂]
  have ht : Integrable (fun z => C + L * g (Y z)) P :=
    (integrable_const _).add (h₃.const_mul _)
  have he := norm_integral_le_of_norm_le ht (f := fun z => f (X z) - f (Y z)) (ae_of_all _ hh)
  rw [integral_add (integrable_const _) (h₃.const_mul _),integral_const_mul] at he
  simpa only [Real.norm_eq_abs,integral_const,probReal_univ,one_smul] using he

theorem compare_recovery (hx : MeasurePreserving X P ν.val)
    (hy : MeasurePreserving Y P μ.val) (hh : ∀ z, |X z 1 - Y z 1| ≤ C) :
    |y ν - y μ| ≤ C := by
  have he := compare_observable hx hy (coordinate_integrable ν 1) (coordinate_integrable μ 1)
    (coordinate_integrable μ 1) (L := 0) (C := C) (by simpa using hh)
  simpa [y] using he

def deviation (w : ℝ) (p : Plane) := |p 1 - w|

theorem deviation_lip (w : ℝ) : LipschitzWith 1 (deviation w) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [Real.dist_eq,deviation,deviation,NNReal.coe_one,one_mul]
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  simpa only [sub_sub_sub_cancel_right,Real.dist_eq,NNReal.coe_one,one_mul] using
    (coordinate_lipschitz 1).dist_le_mul p q

theorem deviation_zero {w : ℝ} (hw : recovery μ = Measure.dirac w) :
    (∫ p, deviation w p ∂μ.val) = 0 := by
  have he := integral_map (μ := μ.val) (coordinate_lipschitz 1).continuous.measurable.aemeasurable
    (f := fun y => |y-w|) (by fun_prop)
  change (∫ r, |r-w| ∂(recovery μ)) = _ at he
  rw [hw,integral_dirac,sub_self,abs_zero] at he
  exact he.symm

theorem deviation_le {w : ℝ} (hw : recovery ν = Measure.dirac w) (μ : Law) :
    (∫ p, deviation w p ∂μ.val) ≤ W₂ μ ν := by
  have he := observable_bound (deviation_lip w) μ ν
  rw [deviation_zero hw,sub_zero,NNReal.coe_one,one_mul] at he
  exact (le_abs_self _).trans he

end KineticCanards.Rise
