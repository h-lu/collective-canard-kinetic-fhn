module

public import Solution.Generator
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
A stationary criterion with the precise Bochner integrability requirements
in FP. The test need not be a finite sum of separated tests.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace KineticCanards

theorem Test.slice {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → ℝ} (h : Test φ)
    {g : F → E} {r : E → F} (hg : ContDiff ℝ ∞ g) (hr : Continuous r)
    (he : ∀ z, r (g z) = z) : Test (fun x => φ (g x)) := by
  have H := h.compact.isCompact.image hr
  refine ⟨h.smooth.comp hg,H.of_isClosed_subset (isClosed_tsupport _) ?_⟩
  apply closure_minimal _ H.isClosed
  exact fun x hx => ⟨g x,subset_tsupport _ hx,he x⟩

theorem Test.fixed_time {ψ : ℝ × Plane → ℝ} (h : Test ψ) (t : ℝ) :
    Test (fun p => ψ (t,p)) :=
  h.slice (g := fun p => (t,p)) (by fun_prop) continuous_snd fun _ => rfl

theorem Test.fixed_space {ψ : ℝ × Plane → ℝ} (h : Test ψ) (p : Plane) :
    Test (fun t => ψ (t,p)) :=
  h.slice (g := fun t => (t,p)) (by fun_prop) continuous_fst fun _ => rfl

theorem Test.fixed_w {V : Plane → ℝ} (h : Test V) (w : ℝ) :
    Test (fun v => V (point v w)) :=
  h.slice (g := fun v => point v w)
    (point_smooth.comp (contDiff_id.prodMk contDiff_const))
    (coordinate_lipschitz 0).continuous fun _ => rfl

def dTime (ψ : ℝ × Plane → ℝ) (z : ℝ × Plane) : ℝ := fderiv ℝ ψ z (1,0)

theorem Test.dTime_test {ψ : ℝ × Plane → ℝ} (h : Test ψ) : Test (dTime ψ) :=
  ⟨(h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    h.compact.fderiv_apply ℝ _⟩

theorem Test.time_deriv {ψ : ℝ × Plane → ℝ} (h : Test ψ) (t : ℝ) (p : Plane) :
    HasDerivAt (fun s => ψ (s,p)) (dTime ψ (t,p)) t := by
  have ht := (hasDerivAt_id' t).prodMk (hasDerivAt_const t p)
  exact (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht

theorem Test.generator_eq {ψ : ℝ × Plane → ℝ} (h : Test ψ)
    (K b a ε D : ℝ) (μ : ℝ → Law) (t : ℝ) (p : Plane) :
    generator K b a ε D μ ψ t p = dTime ψ (t,p) +
      spatial K b a ε D (x (μ t)) (fun z => ψ (t,z)) p := by
  let V := fun z => ψ (t,z)
  have hv := (h.fixed_time t).smooth
  change deriv (fun s => ψ (s,p)) t +
    (f (p 0) - p 1 - K * (p 0 - x (μ t))) * deriv (fun v => V (point v (p 1))) (p 0) +
    ε * (p 0 + a - b * p 1) * deriv (fun w => V (point (p 0) w)) (p 1) +
    D * deriv (deriv (fun v => V (point v (p 1)))) (p 0) = _
  rw [(h.time_deriv t p).deriv, dVV_slice (V := V) hv, dV_slice (V := V) hv,
    dW_slice (V := V) hv,point_eta]
  unfold spatial V
  ring

theorem Test.integral_dTime {ψ : ℝ × Plane → ℝ} (h : Test ψ) (q : Law) :
    Integrable (fun t => ∫ p, dTime ψ (t,p) ∂q.val) ∧
    (∫ t, ∫ p, dTime ψ (t,p) ∂q.val) = 0 := by
  let : IsProbabilityMeasure _ := q.property.1
  have hi : Integrable (dTime ψ) (volume.prod q.val) :=
    h.dTime_test.cont.integrable_of_hasCompactSupport h.dTime_test.compact
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap (f := fun t p => dTime ψ (t,p)) hi]
  have he (p : Plane) : (∫ t, dTime ψ (t,p)) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable (fun t => h.time_deriv t p)
      ((h.dTime_test.fixed_space p).cont.integrable_of_hasCompactSupport
        (h.dTime_test.fixed_space p).compact)
      ((h.fixed_space p).cont.integrable_of_hasCompactSupport (h.fixed_space p).compact)
  simp only [he,integral_zero]

theorem stationary_of_generator {q : Law} {K b a ε D : ℝ}
    (hs : ∀ V : Plane → ℝ, Test V → (∫ p, spatial K b a ε D (x q) V p ∂q.val) = 0) :
    FP K b a ε D univ (fun _ => q) := by
  refine ⟨lawContinuous_iff.mpr continuousOn_const, ?_⟩
  intro ψ hψ hc _
  have h : Test ψ := ⟨hψ,hc⟩
  have ht (t : ℝ) := (h.dTime_test.fixed_time t).integrable q
  have hp (t : ℝ) := ((h.fixed_time t).spatial_test K b a ε D (x q)).integrable q
  dsimp only
  simp only [h.generator_eq]
  refine ⟨?_,?_⟩
  · intro t _
    rw [funext (h.generator_eq K b a ε D (fun _ => q) t)]
    exact (ht t).add (hp t)
  have he (t : ℝ) := hs _ (h.fixed_time t)
  simp_rw [integral_add (ht _) (hp _),he,add_zero]
  rw [integrableOn_univ,Measure.restrict_univ]
  exact h.integral_dTime q

end KineticCanards
