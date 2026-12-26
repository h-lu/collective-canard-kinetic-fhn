module
public import Solution.TimePairing
import Mathlib.Tactic.Ring

/-! Joint regularity of the spatial test derivatives and the kinetic
test expectation with respect to any continuous law. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KineticCanards

def spatialPartial (e : Plane) (ψ : ℝ × Plane → ℝ) (z : ℝ × Plane) :=
  partialAt e (fun p => ψ (z.1,p)) z.2

def spaceTest (K b a ε D m : ℝ) (ψ : ℝ × Plane → ℝ) (z : ℝ × Plane) :=
  spatial K b a ε D m (fun p => ψ (z.1,p)) z.2

def testOutput (K b a ε D : ℝ) (μ : ℝ → Law) (ψ : ℝ × Plane → ℝ) (t : ℝ) :=
  ∫ p, generator K b a ε D μ ψ t p ∂(μ t).val

namespace Test
variable {ψ : ℝ × Plane → ℝ} (h : Test ψ)
include h

theorem joint_partial (e : Plane) : Test (spatialPartial e ψ) := by
  have he : spatialPartial e ψ = fun z => fderiv ℝ ψ z (0,e) := by
    ext z
    have hf := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have hd := (h.smooth.differentiable (by simp) _).hasFDerivAt.comp z.2 hf
    exact congrArg (fun l : Plane →L[ℝ] ℝ => l e) hd.fderiv
  rw [he]
  exact ⟨(h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    h.compact.fderiv_apply ℝ _⟩

theorem joint_spatial (K b a ε D m : ℝ) : Test (spaceTest K b a ε D m ψ) := by
  have hv := h.joint_partial (point 1 0)
  have hw := h.joint_partial (point 0 1)
  have hvv := hv.joint_partial (point 1 0)
  exact ((hv.mul (ψ := fun z => f (z.2 0) - z.2 1 - K*(z.2 0 - m)) (by unfold f; fun_prop)).add
    (hw.mul (ψ := fun z => ε*(z.2 0 + a - b*z.2 1)) (by fun_prop))).add
    (hvv.mul contDiff_const)

theorem generator_int (K b a ε D : ℝ) (μ : ℝ → Law) (t : ℝ) :
    Integrable (generator K b a ε D μ ψ t) (μ t).val := by
  rw [funext (h.generator_eq K b a ε D μ t)]
  exact ((h.dTime_test.fixed_time t).integrable _).add
    (((h.fixed_time t).spatial_test _ _ _ _ _ _).integrable _)

theorem output_eq (K b a ε D : ℝ) (μ : ℝ → Law) (t : ℝ) :
    testOutput K b a ε D μ ψ t = pairing μ (dTime ψ) t +
      applied K b a ε D (fun r => x (μ r)) μ (fun p => ψ (t,p)) t := by
  simp only [testOutput,h.generator_eq]
  exact integral_add ((h.dTime_test.fixed_time t).integrable _)
    (((h.fixed_time t).spatial_test _ _ _ _ _ _).integrable _)

theorem output_cont (K b a ε D : ℝ) {μ : ℝ → Law} {I : Set ℝ} (hc : lawContinuous I μ) :
    ContinuousOn (testOutput K b a ε D μ ψ) I := by
  have h₀ := h.joint_spatial K b a ε D 0
  have hv := h.joint_partial (point 1 0)
  refine ((h.dTime_test.pairing_cont hc).add ((h₀.pairing_cont hc).add
    (((continuousOn_const (c := K)).mul hc.meanX).mul (hv.pairing_cont hc)))).congr ?_
  intro t _
  rw [h.output_eq]
  simp only [Pi.add_apply,Pi.mul_apply]
  congr 1
  unfold applied observable
  conv_lhs => enter [2,p]; rw [spatial_split]
  rw [integral_add (((h.fixed_time t).spatial_test _ _ _ _ _ 0).integrable _)
    ((((h.fixed_time t).diff (point 1 0)).integrable _).const_mul _),integral_const_mul]
  rfl

theorem output_zero (K b a ε D : ℝ) (μ : ℝ → Law) {t : ℝ}
    (ht : t ∉ Prod.fst '' tsupport ψ) : testOutput K b a ε D μ ψ t = 0 := by
  have ho (p : Plane) : (t,p) ∉ tsupport ψ := fun hp => ht ⟨(t,p),hp,rfl⟩
  have hv : (fun p => ψ (t,p)) = (0 : Plane → ℝ) :=
    funext (fun p => zero_off (Subset.rfl) (ho p))
  have hd (p : Plane) : dTime ψ (t,p) = 0 :=
    zero_off (tsupport_fderiv_apply_subset ℝ (1,0)) (ho p)
  rw [h.output_eq,hv]
  have hz (e : Plane) : partialAt e 0 = 0 := by
    ext p
    simp [partialAt]
  simp [pairing,hd,applied,observable,spatial,dV,dW,hz]

end Test
end KineticCanards
