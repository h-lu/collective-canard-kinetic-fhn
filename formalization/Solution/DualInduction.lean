module
public import Solution.WeakStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Continuous induction on the terminal time. The error in the time
approximation is arbitrary at fixed spatial cutoff. Only the first
derivative growth rate enters the remaining estimate. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace KineticCanards.Dual

abbrev Pair := (Plane → ℝ) → ℝ → ℝ

def allowance (W : ℝ → ℝ) (c δ A B t : ℝ) :=
  exp t * A * (∫ r in (0:ℝ)..t, W r) + exp (c*t) * B * δ * t

def Good (U : Pair) (W : ℝ → ℝ) (c δ t : ℝ) : Prop :=
  ∀ {A B V}, Jet 1 A V → Jet 3 B V → |U V t| ≤ allowance W c δ A B t

variable {W : ℝ → ℝ} {U : Pair} {c δ A B T s t : ℝ}

theorem allowance_cont (hT : 0 ≤ T) (hw : ContinuousOn W (Icc 0 T)) (c δ A B : ℝ) :
    ContinuousOn (allowance W c δ A B) (Icc 0 T) := by
  have hi : ContinuousOn (fun t => ∫ r in (0:ℝ)..t, W r) (Icc 0 T) := by
    have he := intervalIntegral.continuousOn_primitive_interval'
      (hw.intervalIntegrable_of_Icc (μ := volume) hT) (left_mem_uIcc)
    rwa [uIcc_of_le hT] at he
  exact ((Real.continuous_exp.continuousOn.mul continuousOn_const).mul hi).add
    (by fun_prop)

theorem allowance_step (hw : ContinuousOn W (Icc 0 T)) (hw₀ : ∀ r, 0 ≤ W r)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hc : 0 ≤ c) (hd : 0 ≤ δ) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    allowance W c δ (exp (t-s)*A) (exp (c*(t-s))*B) s +
      (A * (∫ r in s..t, W r) + B * δ * (t-s)) ≤ allowance W c δ A B t := by
  have he : exp s * exp (t-s) = exp t := by rw [← exp_add,add_sub_cancel]
  have hf : exp (c*s) * exp (c*(t-s)) = exp (c*t) := by rw [← exp_add,← mul_add,add_sub_cancel]
  have ht₀ := hs.trans hst
  have h₁ := (hw.mono (Icc_subset_Icc_right (hst.trans ht))).intervalIntegrable_of_Icc
    (μ := volume) hs
  have h₂ := (hw.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc (μ := volume) hst
  have h₃ := intervalIntegral.integral_nonneg (μ := volume) hst (fun r _ => hw₀ r)
  have h₄ := le_mul_of_one_le_left (mul_nonneg ha h₃) (one_le_exp_iff.mpr ht₀)
  have h₅ := le_mul_of_one_le_left (mul_nonneg (mul_nonneg hb hd) (sub_nonneg.mpr hst))
    (one_le_exp_iff.mpr (mul_nonneg hc ht₀))
  unfold allowance
  rw [← mul_assoc (exp s),he,← mul_assoc (exp (c*s)),hf,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  linarith

theorem good_closed (hT : 0 ≤ T) (hw : ContinuousOn W (Icc 0 T))
    (hu : ∀ {A V}, Jet 1 A V → ContinuousOn (U V) (Icc 0 T)) :
    IsClosed ({t | Good U W c δ t} ∩ Icc 0 T) := by
  let S := {t | Good U W c δ t} ∩ Icc 0 T
  apply isClosed_of_closure_subset
  intro t ht
  have ht' : t ∈ Icc 0 T := closure_minimal inter_subset_right isClosed_Icc ht
  have : (𝓝[S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht
  have hsub : S ⊆ Icc 0 T := inter_subset_right
  refine ⟨?_,ht'⟩
  intro A B V ha hb
  refine le_of_tendsto_of_tendsto (((hu ha).abs t ht').mono hsub).tendsto
    (((allowance_cont hT hw c δ A B) t ht').mono hsub).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hr.1 ha hb

theorem propagate (hT : 0 ≤ T) (hw : ContinuousOn W (Icc 0 T)) (hw₀ : ∀ r, 0 ≤ W r)
    (hu : ∀ {A V}, Jet 1 A V → ContinuousOn (U V) (Icc 0 T)) (hzero : ∀ V, U V 0 = 0)
    (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (hstep : ∀ s ∈ Ico 0 T, ∀ᶠ t in 𝓝[>] s, ∀ {A B V}, Jet 1 A V → Jet 3 B V →
      ∃ F, Jet 1 (exp (t-s)*A) F ∧ Jet 3 (exp (c*(t-s))*B) F ∧
        |U V t - U F s| ≤ A * (∫ r in s..t, W r) + B * δ * (t-s)) :
    Good U W c δ T := by
  apply (good_closed (c := c) (δ := δ) hT hw hu).mem_of_ge_of_forall_exists_gt _ hT
  · intro s hs
    obtain ⟨t,ht,he⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hs.2.2)).and
      (hstep s hs.2)).exists
    refine ⟨t,?_,ht⟩
    intro A B V ha hb
    obtain ⟨F,hF,hG,hb'⟩ := he ha hb
    have ha' := hs.1 hF hG
    have hh := allowance_step hw hw₀ hs.2.1 ht.1.le ht.2 hc hd ha.nonneg hb.nonneg
    exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hb')).trans
      ((add_le_add le_rfl ha').trans (by rw [add_comm]; exact hh))
  · intro A B V _ _
    simp [hzero,allowance]

end KineticCanards.Dual
