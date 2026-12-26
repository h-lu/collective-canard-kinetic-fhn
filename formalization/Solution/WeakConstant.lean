module
public import Solution.TimeTest
import Mathlib.Tactic.Linarith

/-! Continuous weak primitives on unbounded as well as bounded intervals. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace KineticCanards

theorem weak_constant {U : Set ℝ} (ho : IsOpen U) (hU : OrdConnected U) (hne : U.Nonempty)
    {F : ℝ → ℝ} (hf : Continuous F)
    (h : ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α → tsupport α ⊆ U →
      (∫ t, deriv α t * F t) = 0) :
    ∃ c : ℝ, EqOn F (fun _ => c) (closure U) := by
  obtain ⟨g,hg,hgc,hgs,hgi⟩ := unit_test ho hne
  let c := ∫ t, g t * F t
  have hfc : Continuous (fun x => F x - c) := hf.sub continuous_const
  have hh : ∀ᵐ x ∂volume, x ∈ U → F x - c = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hfc.locallyIntegrable.locallyIntegrableOn U)
    intro f hfd hfc' hfs
    let k := ∫ t, f t
    let φ := fun t => f t - k * g t
    have hφ : ContDiff ℝ ∞ φ := hfd.sub (contDiff_const.mul hg)
    have hc : HasCompactSupport φ := hfc'.sub (hgc.mul_left (f := fun _ => k))
    have hs : tsupport φ ⊆ U := (tsupport_sub _ _).trans (union_subset hfs
      (tsupport_mul_subset_right.trans hgs))
    have hi := hfd.continuous.integrable_of_hasCompactSupport (μ := volume) hfc'
    have hi' := hg.continuous.integrable_of_hasCompactSupport (μ := volume) hgc
    have hφi : (∫ t, φ t) = 0 := by
      unfold φ
      rw [integral_sub hi (hi'.const_mul k), integral_const_mul,hgi,mul_one,sub_self]
    obtain ⟨α,hα,hcα,hsα,heα⟩ := primitive_in_open hU hne hφ hc hs hφi
    have he := h α hα hcα hsα
    rw [heα] at he
    have h₁ := integrable_test_mul hfd.continuous hfc' hf
    have h₂ := integrable_test_mul hg.continuous hgc hf
    simp only [φ,sub_mul,mul_assoc] at he
    rw [integral_sub h₁ (h₂.const_mul k),integral_const_mul] at he
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub h₁ (hi.mul_const c), integral_mul_const]
    exact he
  have he : EqOn F (fun _ => c) U := by
    apply Measure.eqOn_of_ae_eq (μ := volume) _ hf.continuousOn continuousOn_const
      (by rw [ho.interior_eq]; exact subset_closure)
    apply (ae_restrict_iff' ho.measurableSet).mpr
    exact hh.mono fun x hx hxu => sub_eq_zero.mp (hx hxu)
  exact ⟨c, he.closure hf continuous_const⟩

/-- Integration by parts for a compact time factor. -/
theorem integrate_product {α F B : ℝ → ℝ} (hα : ContDiff ℝ ∞ α)
    (hc : HasCompactSupport α) (hb : Continuous B) (hd : ∀ t, HasDerivAt F (B t) t) :
    (∫ t, deriv α t * F t + α t * B t) = 0 := by
  have hf := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have ha := contDiff_infty_iff_deriv.mp hα
  apply integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => α t * F t)
  · exact fun t => (ha.1 t).hasDerivAt.mul (hd t)
  · exact (integrable_test_mul ha.2.continuous hc.deriv hf).add
      (integrable_test_mul hα.continuous hc hb)
  · exact integrable_test_mul hα.continuous hc hf

theorem weak_primitive {U : Set ℝ} (ho : IsOpen U) (hU : OrdConnected U) (hne : U.Nonempty)
    {A B : ℝ → ℝ} (ha : Continuous A) (hb : Continuous B)
    (h : ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α → tsupport α ⊆ U →
      (∫ t, deriv α t * A t + α t * B t) = 0) :
    ∀ s ∈ closure U, ∀ t ∈ closure U, A t - A s = ∫ x in s..t, B x := by
  let F := fun y => ∫ t in (0:ℝ)..y, B t
  have hd : ∀ t, HasDerivAt F (B t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
      hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
  have hf := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hc : Continuous (fun x => A x - F x) := ha.sub hf
  have hg : ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α → tsupport α ⊆ U →
      (∫ t, deriv α t * (A t - F t)) = 0 := by
    intro α hα hcomp hsup
    have h₁ := h α hα hcomp hsup
    have h₂ := integrate_product hα hcomp hb hd
    have h₃ := (contDiff_infty_iff_deriv.mp hα).2.continuous
    have ia := integrable_test_mul h₃ hcomp.deriv ha
    have ib := integrable_test_mul hα.continuous hcomp hb
    have iF := integrable_test_mul h₃ hcomp.deriv hf
    rw [integral_add ia ib] at h₁
    rw [integral_add iF ib] at h₂
    simp only [mul_sub]
    rw [integral_sub ia iF, sub_eq_zero]
    exact add_right_cancel (h₁.trans h₂.symm)
  obtain ⟨c,he⟩ := weak_constant ho hU hne hc hg
  intro s hs t ht
  have e : A t - F t = A s - F s := (he ht).trans (he hs).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hb.intervalIntegrable _ _)]
  linarith

end KineticCanards
