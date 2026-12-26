module
public import Solution.ProcessGenerator
public import Solution.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiation in the explicit time argument under a varying law.
The Taylor error is uniform in the spatial point. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KineticCanards

def pairing (μ : ℝ → Law) (ψ : ℝ × Plane → ℝ) (t : ℝ) := ∫ p, ψ (t,p) ∂(μ t).val

theorem integral_bound (q : Law) {F : Plane → ℝ} {C : ℝ} (h : ∀ p, |F p| ≤ C) :
    |∫ p, F p ∂q.val| ≤ C := by
  let _ := q.property.1
  rw [← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le (integrable_const (μ := q.val) C)
    (f := F) (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact h p)
  simpa using hh

namespace Test
variable {ψ : ℝ × Plane → ℝ} (h : Test ψ) {I : Set ℝ} {μ : ℝ → Law}

theorem time_bound {L : ℝ≥0} (hl : LipschitzWith L ψ) (t s : ℝ) (p : Plane) :
    |ψ (t,p) - ψ (s,p)| ≤ L*|t-s| := by
  simpa only [Prod.dist_eq,dist_self,max_eq_left (abs_nonneg (t-s)),Real.dist_eq]
    using hl.dist_le_mul (t,p) (s,p)

include h
theorem pairing_cont (hc : lawContinuous I μ) : ContinuousOn (pairing μ ψ) I := by
  obtain ⟨L,hL⟩ := h.lip
  intro s hs
  have he := (h.fixed_time s).integral_cont hc s hs
  apply tendsto_of_sub_tendsto_zero _ he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun t => (L:ℝ)*|t-s|) (𝓝[I] s) (𝓝 0) := by
    simpa using! (((continuous_const (y := (L:ℝ))).mul
      (continuous_id'.sub (continuous_const (y := s))).abs).continuousWithinAt
        (s := I) (x := s)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  refine Eventually.of_forall fun t => ?_
  simp only [Pi.sub_apply,pairing,Real.norm_eq_abs]
  rw [← integral_sub ((h.fixed_time t).integrable _) ((h.fixed_time s).integrable _)]
  exact integral_bound (μ t) (time_bound hL t s)

theorem time_error {L : ℝ≥0} (hl : LipschitzWith L (dTime ψ)) (t s : ℝ) (p : Plane) :
    |ψ (t,p) - ψ (s,p) - (t-s)*dTime ψ (s,p)| ≤ L*|t-s|^2 := by
  let F := fun r => ψ (s+r*(t-s),p) - r*(t-s)*dTime ψ (s,p)
  let G := fun r => (t-s) * (dTime ψ (s+r*(t-s),p) - dTime ψ (s,p))
  have hf (r : ℝ) : HasDerivAt F (G r) r := by
    have hr := (hasDerivAt_id' r).mul_const (t-s)
    convert! ((h.time_deriv _ p).comp r (hr.const_add s)).sub
      (hr.mul_const (dTime ψ (s,p))) using 1
    unfold G
    ring
  have hg (r : ℝ) (hr : r ∈ Icc 0 1) : |G r| ≤ L*|t-s|^2 := by
    have he := time_bound hl (s+r*(t-s)) s p
    rw [add_sub_cancel_left] at he
    unfold G
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
      (abs_smul_unit hr _) L.coe_nonneg)) (abs_nonneg _)).trans ?_
    exact le_of_eq (by ring)
  have he := scalar_error hf hg
  simp only [F,zero_mul,one_mul,add_sub_cancel,add_zero,sub_zero] at he
  rwa [sub_right_comm]

theorem time_expected {L : ℝ≥0} (hl : LipschitzWith L (dTime ψ)) (t s : ℝ) (q : Law) :
    |(∫ p, ψ (t,p) ∂q.val) - (∫ p, ψ (s,p) ∂q.val) -
      (t-s)*(∫ p, dTime ψ (s,p) ∂q.val)| ≤ L * |t-s|^2 := by
  have he := integral_bound q (h.time_error hl t s)
  have hi := (h.fixed_time t).integrable q
  have hj := (h.fixed_time s).integrable q
  have hk := (h.dTime_test.fixed_time s).integrable q
  erw [integral_sub (hi.sub hj) (hk.const_mul _),integral_sub hi hj,integral_const_mul] at he
  exact he

theorem pairing_deriv (hc : lawContinuous I μ) {s : ℝ} (hs : s ∈ interior I) :
    HasDerivAt (fun t => pairing μ ψ t - observable μ (fun p => ψ (s,p)) t)
      (pairing μ (dTime ψ) s) s := by
  obtain ⟨L,hL⟩ := h.dTime_test.lip
  have he := ((h.dTime_test.fixed_time s).integral_cont hc).continuousAt
    (mem_interior_iff_mem_nhds.mp hs)
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_of_sub_tendsto_zero _ (he.tendsto.mono_left nhdsWithin_le_nhds)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun t => (L:ℝ)*|t-s|) (𝓝[≠] s) (𝓝 0) := by
    simpa using! (((continuous_const (y := (L:ℝ))).mul
      (continuous_id'.sub (continuous_const (y := s))).abs).continuousWithinAt
        (s := {s}ᶜ) (x := s)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : t-s ≠ 0 := sub_ne_zero.mpr ht
  simp only [Real.norm_eq_abs,Pi.sub_apply,slope_def_field,pairing,observable,sub_self,sub_zero]
  rw [div_sub' hp,abs_div,div_le_iff₀ (abs_pos.mpr hp)]
  rw [mul_assoc,← sq]
  exact h.time_expected hL t s (μ t)

end Test
end KineticCanards
