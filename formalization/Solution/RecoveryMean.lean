module
public import Solution.Recovery
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The recovery mean equation, including the initial value. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards
open KineticCanards.Trunc

theorem integral_recoveryDrift (μ : Law) (b a ε : ℝ) :
    (∫ p, recoveryDrift b a ε p ∂μ.val) = ε * (x μ + a - b * y μ) := by
  let : IsProbabilityMeasure _ := μ.property.1
  have h₁ := coordinate_integrable μ 0
  have h₂ := coordinate_integrable μ 1
  unfold recoveryDrift
  rw [integral_const_mul,integral_sub (show Integrable (fun p : Plane => p 0 + a) μ.val from h₁.add (integrable_const a)) (h₂.const_mul b),
    integral_add h₁ (integrable_const _),integral_const_mul,integral_const]
  simp [x,y]

theorem FP.mean_recovery {K b a ε D : ℝ} {I : Set ℝ} {μ : ℝ → Law}
    (hfp : FP K b a ε D I μ) (hI : TimeDomain I) :
    EvolvesOn I (fun t => y (μ t)) (fun t => ε * (x (μ t) + a - b * y (μ t))) := by
  obtain ⟨C,h⟩ := bound_exists
  let V := fun n (_ : ℝ) (p : Plane) => recoveryDrift b a ε p * deriv (ramp n) (p 1)
  let A := fun n t => ∫ p, ramp n (p 1) ∂(μ t).val
  have hV := fun n => hfp.vertical hI (ramp_test n)
  have h₁ : ∀ t ∈ I, Tendsto (fun n => A n t) atTop (𝓝 (y (μ t))) := by
    intro t _
    apply limit_expectation (μ t) (V := fun n p => ramp n (p 1))
      (v := fun p => p 1) (C := 1)
    · exact fun n => (ramp_test n).cont.comp (coordinate_lipschitz 1).continuous
    · intro n p
      rw [one_mul]
      exact (ramp_le _ _).trans (coord_le_envelope _ _)
    · exact fun p => (eventually_ramp (p 1)).mono fun _ h' => h'.1
  have h₂ : ∀ n t, Continuous (V n t) := by
    intro n t
    have hd := (ramp_test n).deriv_test.cont
    unfold V recoveryDrift
    fun_prop
  have h₃ : ∀ n t p, |V n t p| ≤ |ε| * (1 + |a| + |b|) * (1+C) * envelope p := by
    intro n t p
    unfold V
    rw [abs_mul, mul_right_comm _ (1+C)]
    have hB := recoveryDrift_bound b a ε p
    exact mul_le_mul hB (h.ramp_deriv_le _ _) (abs_nonneg _) ((abs_nonneg _).trans hB)
  have h₄ : ∀ t p, ∀ᶠ n in atTop, V n t p = recoveryDrift b a ε p := by
    intro t p
    filter_upwards [eventually_ramp (p 1)] with n hn
    simp [V,hn.2]
  have he := (EvolvesOn.expectation_limit hI hfp.1 (A := A) (V := V)
    (v := fun _ => recoveryDrift b a ε) (a := fun t => y (μ t))
    (fun n => (hV n).1) h₁ (fun n => (hV n).2) h₂ continuousOn_const h₃ h₄).1
  simpa only [integral_recoveryDrift] using he

theorem FP.hasDerivAt_y {K b a ε D : ℝ} {I : Set ℝ} {μ : ℝ → Law}
    (hfp : FP K b a ε D I μ) (hI : TimeDomain I) {t : ℝ} (ht : t ∈ interior I) :
    HasDerivAt (fun s => y (μ s)) (ε * (x (μ t) + a - b * y (μ t))) t := by
  apply (hfp.mean_recovery hI).deriv _ ht
  have hx := hfp.1.meanX
  have hy := hfp.1.meanY
  fun_prop

theorem Cycle.periodic.hasDerivAt_y {K b a ε R : ℝ} {g : Geometry} {q : Cycle}
    (hq : q.periodic g K b a ε R) (t : ℝ) :
    HasDerivAt (fun s => y (q.μ s)) (ε * (x (q.μ t) + a - b * y (q.μ t))) t :=
  hq.2.2.2.1.hasDerivAt_y .entire (by simp)

end KineticCanards
