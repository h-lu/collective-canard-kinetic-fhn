module
public import Solution.RightEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weak generator formula for a continuous forcing, derived from the
pathwise ODE and the independent Gaussian increment. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace KineticCanards.Driven
open Wiener

variable {K b ε D : ℝ} (h : Range K b ε) (a : ℝ) (hD : 0 ≤ D) (m : Signal)
  (q : Law) {V : Plane → ℝ} (hv : Test V) {s t : ℝ}

theorem scale_cube (hD : 0 ≤ D) (hst : s ≤ t) :
    scale D s t ^ 3 = scale D s t * (2*D) * (t-s) := by
  have he : scale D s t ^ 2 = 2*D*(t-s) := by
    rw [scale,Real.sq_sqrt (by positivity),abs_of_nonneg (sub_nonneg.mpr hst)]
  rw [pow_succ,he]
  ring

theorem combine_errors {x y z B H s t R S : ℝ}
    (h₁ : |x-z-B| ≤ R*(t-s)) (h₂ : |z-y-H*(t-s)| ≤ S*(t-s)) :
    |x-y-((B+t*H)-(0+s*H))| ≤ (R+S)*(t-s) := by
  rw [show x-y-((B+t*H)-(0+s*H)) = (x-z-B)+(z-y-H*(t-s)) from by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

include hv
theorem diffusion_error {C : ℝ≥0} (hC : LipschitzWith C (dV (dV V))) (hs : 0 ≤ s)
    (hst : s ≤ t) :
    |(∫ z, V (shift (delta D s t z) (random h a D m s z)) ∂product q) -
      observable (evolution h a hD m q) V s -
      (D*observable (evolution h a hD m q) (dV (dV V)) s)*(t-s)| ≤
      (C * scale D s t * (2*D) * (∫ z, |z|^3 ∂normal)) * (t-s) := by
  have he := diffusion_step h a hD m q hv hC hs hst
  rw [observable_map h a hD m q hv hs,
    observable_map h a hD m q ((hv.diff _).diff _) hs,mul_right_comm D]
  rw [scale_cube hD hst] at he
  exact he.trans (le_of_eq (by ring))

theorem right_generator (hs : s ∈ interior (Ici (0:ℝ))) :
    HasDerivWithinAt (observable (evolution h a hD m q) V)
      (applied K b a ε D m (evolution h a hD m q) V s) (Ioi s) s := by
  have hs₀ : 0 ≤ s := interior_subset hs
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := s) (b := s+1)).exists_bound_of_continuousOn
    m.continuous.continuousOn
  obtain ⟨L,hL₀,hL⟩ := first_error hv K b a ε M
  obtain ⟨C,hC⟩ := ((hv.diff (point 1 0)).diff (point 1 0)).lip
  let H := D*observable (evolution h a hD m q) (dV (dV V)) s
  let B := applied K b a ε 0 m (evolution h a hD m q) V
  let E := fun t => L * modulusMean D s t +
    C * scale D s t * (2*D) * (∫ z, |z|^3 ∂normal)
  have he : Tendsto E (𝓝[>] s) (𝓝 0) := by
    have hc : Continuous (fun t => modulusMean D s t) :=
      (modulusMean_cont D).comp (continuous_const.prodMk continuous_id')
    have hg : Continuous E := by unfold E scale; fun_prop
    have ho : E s = 0 := by simp [E,scale]
    exact ho ▸ hg.continuousWithinAt
  have hc : ContinuousOn B (Ici 0) := hv.applied_cont (evolution_continuous h a hD m q)
    m.continuous.continuousOn K b a ε 0
  have hd : HasDerivAt (fun t => t*H) H s := by
    simpa only [one_mul] using (hasDerivAt_id' s).mul_const H
  rw [hv.applied_split]
  apply right_of_error ((right_integral hc hs).add hd).hasDerivWithinAt he
  filter_upwards [Ioc_mem_nhdsGT (lt_add_one s)] with t ht
  have hm (r : ℝ) (hr : r ∈ Icc s t) : |m r| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hM r ⟨hr.1,hr.2.trans ht.2⟩
  simp only [Pi.add_apply,intervalIntegral.integral_same]
  exact combine_errors (drift_step h a hD m q hv hL₀ hL hm hs₀ ht.1.le)
    (diffusion_error h a hD m q hv hC hs₀ ht.1.le)

omit hv in
theorem evolution_linear : LinearFP K b a ε D m (Ici 0) (evolution h a hD m q) := by
  have hc := evolution_continuous h a hD m q
  refine ⟨hc,?_⟩
  intro V hv
  exact evolves_of_right (TimeDomain.forward 0) (hv.integral_cont hc)
    (hv.applied_cont hc m.continuous.continuousOn K b a ε D)
    (fun _ hs => right_generator h a hD m q hv hs)

end KineticCanards.Driven
