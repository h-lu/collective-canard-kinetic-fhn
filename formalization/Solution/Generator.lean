module
public import Solution.Spatial
import Mathlib.Tactic.Ring

/-! Exact separation of the time test in the kinetic generator. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace KineticCanards

def tensorTest {E : Type*} (α : ℝ → ℝ) (V : E → ℝ) (p : ℝ × E) := α p.1 * V p.2

theorem tensor_support {E : Type*} [TopologicalSpace E] (α : ℝ → ℝ) (V : E → ℝ) :
    tsupport (tensorTest α V) ⊆ tsupport α ×ˢ tsupport V := by
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro z hz
  have h := mul_ne_zero_iff.mp (show α z.1 * V z.2 ≠ 0 from hz)
  exact ⟨subset_tsupport α h.1, subset_tsupport V h.2⟩

theorem Test.tensor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ → ℝ} {V : E → ℝ} (h : Test α) (hv : Test V) : Test (tensorTest α V) :=
  ⟨(h.smooth.comp contDiff_fst).mul (hv.smooth.comp contDiff_snd),
    (h.compact.isCompact.prod hv.compact.isCompact).of_isClosed_subset
      (isClosed_tsupport _) (tensor_support _ _)⟩

/-- Spatial operator at prescribed voltage mean m. -/
def spatial (K b a ε D m : ℝ) (V : Plane → ℝ) (p : Plane) :=
  (f (p 0) - p 1 - K * (p 0 - m)) * dV V p +
    ε * (p 0 + a - b * p 1) * dW V p + D * dV (dV V) p

theorem Test.spatial_test {V : Plane → ℝ} (h : Test V) (K b a ε D m : ℝ) :
    Test (spatial K b a ε D m V) := by
  have hv : Test (dV V) := h.diff _
  have hw : Test (dW V) := h.diff _
  have hvv : Test (dV (dV V)) := hv.diff _
  exact ((hv.mul (ψ := fun p => f (p 0) - p 1 - K * (p 0 - m)) (by unfold f; fun_prop)).add
    (hw.mul (ψ := fun p => ε * (p 0 + a - b * p 1)) (by fun_prop))).add
    (hvv.mul contDiff_const)

theorem spatial_split (K b a ε D m : ℝ) (V : Plane → ℝ) (p : Plane) :
    spatial K b a ε D m V p = spatial K b a ε D 0 V p + K*m * dV V p := by
  unfold spatial
  ring

theorem Test.spatial_continuous {I : Set ℝ} {μ : ℝ → Law} {V : Plane → ℝ}
    (h : Test V) (hc : lawContinuous I μ) (K b a ε D : ℝ) :
    ContinuousOn (fun t => ∫ p, spatial K b a ε D (x (μ t)) V p ∂(μ t).val) I := by
  have h₀ := h.spatial_test K b a ε D 0
  have hv : Test (dV V) := h.diff _
  refine ((h₀.integral_cont hc).add (((continuousOn_const (c := K)).mul hc.meanX).mul
    (hv.integral_cont hc))).congr ?_
  intro t _
  simp only [Pi.add_apply, Pi.mul_apply]
  conv_lhs => enter [2,p]; rw [spatial_split]
  rw [integral_add (h₀.integrable _) ((hv.integrable _).const_mul _), integral_const_mul]

theorem generator_tensor (K b a ε D : ℝ) (μ : ℝ → Law)
    {α : ℝ → ℝ} {V : Plane → ℝ} (hα : Test α) (h : Test V) (t : ℝ) (p : Plane) :
    generator K b a ε D μ (tensorTest α V) t p =
      deriv α t * V p + α t * spatial K b a ε D (x (μ t)) V p := by
  have hv : deriv (fun v => α t * V (point v (p 1))) =
      fun v => α t * dV V (point v (p 1)) :=
    funext fun v => (deriv_const_mul_field _).trans (congrArg _ (dV_slice h.smooth _ _))
  change deriv (fun s => α s * V p) t +
    (f (p 0) - p 1 - K * (p 0 - x (μ t))) * deriv (fun v => α t * V (point v (p 1))) (p 0) +
    ε * (p 0 + a - b * p 1) * deriv (fun w => α t * V (point (p 0) w)) (p 1) +
    D * deriv (deriv (fun v => α t * V (point v (p 1)))) (p 0) = _
  rw [hv, deriv_const_mul_field, deriv_const_mul_field, dW_slice h.smooth,
    dV_slice (partial_smooth h.smooth _), point_eta, deriv_mul_const (hα.smooth.differentiable
      (by simp) t) (V p)]
  simp only [point_eta]
  unfold spatial
  ring

theorem FP.evolves {K b a ε D : ℝ} {I : Set ℝ} {μ : ℝ → Law}
    (hfp : FP K b a ε D I μ) (hI : TimeDomain I) {V : Plane → ℝ} (h : Test V) :
    EvolvesOn I (fun t => ∫ p, V p ∂(μ t).val)
      (fun t => ∫ p, spatial K b a ε D (x (μ t)) V p ∂(μ t).val) := by
  apply weak_time hI (h.integral_cont hfp.1) (h.spatial_continuous hfp.1 _ _ _ _ _)
  intro α hd hc hs
  have hα := (⟨hd,hc⟩ : Test α)
  have ht := hα.tensor h
  have hsup := (tensor_support α V).trans (prod_mono hs (subset_univ _))
  have he := (hfp.2 _ ht.smooth ht.compact hsup).2.2
  change (∫ t in I, ∫ p, generator K b a ε D μ (tensorTest α V) t p ∂(μ t).val) = 0 at he
  apply Eq.trans _ he
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [generator_tensor _ _ _ _ _ _ hα h]
  rw [integral_add ((h.integrable _).const_mul _)
    (((h.spatial_test K b a ε D _).integrable _).const_mul _),
    integral_const_mul, integral_const_mul]

end KineticCanards
