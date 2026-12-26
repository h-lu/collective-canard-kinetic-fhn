module

public import Statement
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Topology.TietzeExtension

/-! Tests on open time intervals, with compact support retained under integration. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology

namespace KineticCanards

theorem zero_off {X E : Type*} [TopologicalSpace X] [Zero E] {f : X → E}
    {s : Set X} (hs : tsupport f ⊆ s) {x} (hx : x ∉ s) : f x = 0 :=
  by_contra fun h => hx (hs (subset_tsupport f h))

theorem compact_primitive {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsub : tsupport φ ⊆ Icc a b) (hi : (∫ t, φ t) = 0) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ Icc a b ∧
      deriv α = φ := by
  let α := fun x => ∫ t in a..x, φ t
  have h := hφ.continuous
  have hα : ∀ x, HasDerivAt α (φ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have he : deriv α = φ := funext fun x => (hα x).deriv
  have hc : ContDiff ℝ ∞ α := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hα x).differentiableAt, he.symm ▸ hφ⟩
  have hs : tsupport α ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra hn
    apply hx
    unfold α
    rcases not_and_or.mp hn with ha|hb
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (not_le.mp ha).le,
        integral_Ioc_eq_integral_Ioo]
      rw [setIntegral_eq_zero_of_forall_eq_zero (t := Ioo x a) fun t ht =>
        zero_off hsub (fun hh => ht.2.not_ge hh.1),neg_zero]
    · have hxa := hab.trans (not_le.mp hb).le
      rw [intervalIntegral.integral_of_le hxa, ← integral_Icc_eq_integral_Ioc,
        setIntegral_eq_integral_of_forall_compl_eq_zero, hi]
      exact fun t ht => zero_off (hsub.trans (Icc_subset_Icc_right (not_le.mp hb).le)) ht
  exact ⟨α,hc,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,hs,he⟩

theorem primitive_in_open {U : Set ℝ} (hU : OrdConnected U) (hne : U.Nonempty)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) (hi : (∫ t, φ t) = 0) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧ tsupport α ⊆ U ∧ deriv α = φ := by
  obtain ⟨x,hx⟩ := hne
  have hk := hc.isCompact.insert x
  have hiU : insert x (tsupport φ) ⊆ U := insert_subset hx hs
  obtain ⟨a,ha⟩ := hk.exists_isLeast (insert_nonempty _ _)
  obtain ⟨b,hb⟩ := hk.exists_isGreatest (insert_nonempty _ _)
  have hsub : tsupport φ ⊆ Icc a b := fun _ h => ⟨ha.2 (mem_insert_of_mem _ h),
    hb.2 (mem_insert_of_mem _ h)⟩
  obtain ⟨α,h₁,h₂,h₃,h₄⟩ := compact_primitive (ha.2 hb.1) hφ hsub hi
  exact ⟨α,h₁,h₂,h₃.trans (hU.out (hiU ha.1) (hiU hb.1)),h₄⟩

theorem unit_test {U : Set ℝ} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧ (∫ x, g x) = 1 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr, half_lt_self hr⟩
  exact ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,
    by rw [b.tsupport_normed_eq]; exact hs,b.integral_normed⟩

theorem integrable_test_mul {φ F : ℝ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hF : Continuous F) : Integrable (fun t => φ t * F t) :=
  (hφ.mul hF).integrable_of_hasCompactSupport hc.mul_right

end KineticCanards
