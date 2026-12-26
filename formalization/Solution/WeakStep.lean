module
public import Solution.FrozenStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Local comparison with the actual weak equation. The time neighborhood
may depend on the input and the two times' laws through continuity, but
it is independent of the backward test and its bounds.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Dual

theorem integral_error {s t A J Q : ℝ} {U W : ℝ → ℝ} (hst : s ≤ t)
    (hu : ContinuousOn U (Icc s t)) (hw : ContinuousOn W (Icc s t))
    (hb : ∀ r ∈ Icc s t, |U r - J| ≤ A * W r + Q) :
    |(∫ r in s..t, U r) - (t-s)*J| ≤ A * (∫ r in s..t, W r) + Q*(t-s) := by
  have hi := hu.intervalIntegrable_of_Icc (μ := volume) hst
  have hj := (hw.intervalIntegrable_of_Icc (μ := volume) hst).const_mul A
  have hk := intervalIntegral.integral_mono_on (μ := volume) hst
    ((hu.sub (continuousOn_const (c := J))).abs.intervalIntegrable_of_Icc hst)
    (hj.add (intervalIntegrable_const (c := Q))) hb
  have he := (intervalIntegral.abs_integral_le_integral_abs hst).trans hk
  erw [intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_add hj intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,mul_comm (t-s) Q] at he
  exact he

variable {K b a ε D M L s t T A B : ℝ} {m : ℝ → ℝ} {μ : ℝ → Law} {n : ℕ} {V : Plane → ℝ}

def changeBound (K L : ℝ) (m : ℝ → ℝ) (μ : ℝ → Law) (s r : ℝ) :=
  |K| * |m r-m s| + 2*L*W₂ (μ r) (μ s)

theorem small_change (K L : ℝ) (hm : Continuous m) (hc : lawContinuous (Ici 0) μ)
    (hs : 0 ≤ s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] s, ∀ r ∈ Icc s t, changeBound K L m μ s r ≤ δ := by
  have hd : ContinuousOn (fun r => W₂ (μ r) (μ s)) (Ici 0) := by
    simp only [w₂_dist]
    exact (continuous_id'.dist (continuous_const (y := asP2 (μ s)))).comp_continuousOn
      (lawContinuous_iff.mp hc)
  have he : ContinuousOn (changeBound K L m μ s) (Ici 0) := by
    unfold changeBound
    fun_prop
  have h₀ : changeBound K L m μ s s < δ := by simpa [changeBound,w₂_self] using hδ
  have hh := ((he s hs).mono (Ioi_subset_Ici_self.trans
    (Ici_subset_Ici.mpr hs))).tendsto.eventually (gt_mem_nhds h₀)
  obtain ⟨u,hu,hU⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  filter_upwards [Ioc_mem_nhdsGT hu] with t ht
  intro r hr
  rcases hr.1.eq_or_lt with rfl|hr'
  · exact h₀.le
  exact (show changeBound K L m μ s r < δ from hU ⟨hr',hr.2.trans ht.2⟩).le

theorem local_error (hf : Frozen n K b a ε D (m s) L) (hm : |m t| ≤ M)
    (ha : Jet 1 A V) (hb : Jet 3 B V) :
    |applied K b a ε D m μ (mask n V) t -
      observable μ (mainOp n K b a ε D (m s) V) s| ≤
    A * observable μ (tail K b a ε D M n) t + B * changeBound K L m μ s t := by
  let X := observable μ (mainOp n K b a ε D (m t) V) t
  let Y := observable μ (mainOp n K b a ε D (m s) V) t
  rw [changeBound,mul_add B]
  refine (abs_sub_le _ X _).trans (add_le_add (expect_error _ _ _ _ _ _ hm ha (μ t)) ?_)
  exact (abs_sub_le _ Y _).trans (add_le_add (main_variation n K b a ε D _ _ hb _)
    (frozen_variation hf hb _ _))

theorem short_estimate {δ : ℝ} (he : LinearFP K b a ε D m (Ici 0) μ)
    (hm : Continuous m) (hD : 0 ≤ D) (n : ℕ) (hδ : 0 < δ) (hs : s ∈ Ico 0 T)
    (hM : ∀ r ∈ Icc 0 T, |m r| ≤ M) :
    ∀ᶠ t in 𝓝[>] s, ∀ {A B V}, Jet 1 A V → Jet 3 B V →
      |observable μ (mask n V) t -
        observable μ (mask n (step (field n K (m s)) (recoveryDrift b a ε) D (t-s) V)) s| ≤
      A * (∫ r in s..t, observable μ (tail K b a ε D M n) r) + B * δ * (t-s) := by
  obtain ⟨L,_,hL⟩ := main_jet n K b a ε D (m s)
  obtain ⟨R,hR,hr⟩ := field_bound n K b a ε (m s)
  have hδ' := half_pos hδ
  have hc : Tendsto (fun t => remainder D R (t-s)) (𝓝[>] s) (𝓝 0) := by
    have ht : Continuous (fun t => remainder D R (t-s)) :=
      (remainder_cont _ _).comp (continuous_id'.sub continuous_const)
    simpa using ht.continuousWithinAt.tendsto (s := Ioi s) (x := s)
  filter_upwards [Ioc_mem_nhdsGT hs.2,small_change K L hm he.cont hs.1 hδ',
    hc.eventually (gt_mem_nhds hδ')] with t ht hw hk
  intro A B V ha hb
  have hst := ht.1.le
  have hsub : Icc s t ⊆ Ici (0:ℝ) := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs.1)
  have hcu := ((mask_test n ha.smooth).applied_cont he.cont hm.continuousOn K b a ε D).mono hsub
  have hcw := (tail_cont K b a ε D M n he.cont).mono hsub
  have h₁ := integral_error (A := A) (Q := B*(δ/2))
    (J := observable μ (mainOp n K b a ε D (m s) V) s) hst hcu hcw (fun r h =>
      (local_error (μ := μ) (m := m) (s := s) (t := r) hL
        (hM r ⟨hs.1.trans h.1,h.2.trans ht.2⟩) ha hb).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw r h) hb.nonneg)))
  rw [← he.evolves _ (mask_test n ha.smooth) s hs.1 t (hs.1.trans hst)] at h₁
  have h₂ := (expected_step n K b a ε (m s) hD (sub_nonneg.mpr hst) hR hr hb (μ s)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk.le hb.nonneg) (sub_nonneg.mpr hst))
  unfold observable at h₁ ⊢
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end KineticCanards.Dual
