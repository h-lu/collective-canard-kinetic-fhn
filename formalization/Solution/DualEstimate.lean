module
public import Solution.DualInduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use precisely the same backward test for both laws. Sending the
time error to zero at fixed cutoff removes all high derivative constants. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace KineticCanards.Dual

def gap (μ ν : ℝ → Law) (n : ℕ) (V : Plane → ℝ) (t : ℝ) :=
  observable μ (mask n V) t - observable ν (mask n V) t

def loss (K b a ε D M : ℝ) (μ ν : ℝ → Law) (n : ℕ) (t : ℝ) :=
  observable μ (tail K b a ε D M n) t + observable ν (tail K b a ε D M n) t

variable {K b a ε D M T δ : ℝ} {m : ℝ → ℝ} {μ ν : ℝ → Law}

theorem loss_cont (hμ : lawContinuous (Ici 0) μ) (hν : lawContinuous (Ici 0) ν)
    (K b a ε D M : ℝ) (n : ℕ) :
    ContinuousOn (loss K b a ε D M μ ν n) (Ici 0) :=
  (tail_cont _ _ _ _ _ _ _ hμ).add (tail_cont _ _ _ _ _ _ _ hν)

theorem loss_nonneg (K b a ε D M : ℝ) (μ ν : ℝ → Law) (n : ℕ) (t : ℝ) :
    0 ≤ loss K b a ε D M μ ν n t :=
  add_nonneg (integral_nonneg (tail_nonneg _ _ _ _ _ _ _))
    (integral_nonneg (tail_nonneg _ _ _ _ _ _ _))

theorem loss_integral (hμ : lawContinuous (Ici 0) μ) (hν : lawContinuous (Ici 0) ν)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (K b a ε D M : ℝ) (n : ℕ) :
    (∫ r in s..t, loss K b a ε D M μ ν n r) =
    (∫ r in s..t, observable μ (tail K b a ε D M n) r) +
    (∫ r in s..t, observable ν (tail K b a ε D M n) r) := by
  have hsub : Icc s t ⊆ Ici (0:ℝ) := Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)
  exact intervalIntegral.integral_add
    (((tail_cont _ _ _ _ _ _ _ hμ).mono hsub).intervalIntegrable_of_Icc hst)
    (((tail_cont _ _ _ _ _ _ _ hν).mono hsub).intervalIntegrable_of_Icc hst)

theorem loss_limit (hμ : lawContinuous (Ici 0) μ) (hν : lawContinuous (Ici 0) ν)
    (hT : 0 ≤ T) (K b a ε D M : ℝ) :
    Tendsto (fun n => ∫ r in (0:ℝ)..T, loss K b a ε D M μ ν n r) atTop (𝓝 0) := by
  have hh := (tail_limit K b a ε D M hμ hT).add (tail_limit K b a ε D M hν hT)
  simpa only [loss_integral hμ hν le_rfl hT,zero_add] using! hh

theorem dual_bound (h : Driven.Range K b ε) (hD : 0 ≤ D) (hm : Continuous m)
    (hμ : LinearFP K b a ε D m (Ici 0) μ) (hν : LinearFP K b a ε D m (Ici 0) ν)
    (h₀ : μ 0 = ν 0) (n : ℕ) (hT : 0 ≤ T) (hM : ∀ r ∈ Icc 0 T, |m r| ≤ M) :
    ∃ c : ℝ, ∀ δ > 0, Good (gap μ ν n) (loss K b a ε D M μ ν n) c δ T := by
  obtain ⟨C,hC,hF⟩ := stable_exists h a n
  refine ⟨24*C,?_⟩
  intro δ hδ
  have hu : ∀ {A V}, Jet 1 A V → ContinuousOn (gap μ ν n V) (Icc 0 T) := by
    intro A V hv
    have ht := mask_test n hv.smooth
    exact ((ht.integral_cont hμ.cont).sub (ht.integral_cont hν.cont)).mono Icc_subset_Ici_self
  apply propagate hT ((loss_cont hμ.cont hν.cont _ _ _ _ _ _ n).mono Icc_subset_Ici_self)
    (loss_nonneg _ _ _ _ _ _ _ _ _) hu (fun V => by simp [gap,observable,h₀])
    (by positivity) hδ.le
  intro s hs
  have hh : ∀ᶠ t in 𝓝[>] s, (t-s)*C < 1 := by
    have hl : Continuous (fun t => (t-s)*C) := by fun_prop
    exact hl.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by simp))
  filter_upwards [short_estimate hμ hm hD n (half_pos hδ) hs hM,
    short_estimate hν hm hD n (half_pos hδ) hs hM,hh,self_mem_nhdsWithin] with t ht ht' hh hst
  intro A B V ha hb
  have ht₀ : s ≤ t := (mem_Ioi.mp hst).le
  refine ⟨step (field n K (m s)) (recoveryDrift b a ε) D (t-s) V,
    step_first (hF _) ha (sub_nonneg.mpr ht₀) hh.le D,
    step_jet (hF _) hb (sub_nonneg.mpr ht₀) D,?_⟩
  rw [loss_integral hμ.cont hν.cont hs.1 ht₀]
  have h₁ := ht ha hb
  have h₂ := ht' ha hb
  unfold gap
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem dual_tail (h : Driven.Range K b ε) (hD : 0 ≤ D) (hm : Continuous m)
    (hμ : LinearFP K b a ε D m (Ici 0) μ) (hν : LinearFP K b a ε D m (Ici 0) ν)
    (h₀ : μ 0 = ν 0) (n : ℕ) (hT : 0 ≤ T) (hM : ∀ r ∈ Icc 0 T, |m r| ≤ M)
    {B : ℝ} {V : Plane → ℝ} (hv : Jet 3 B V) :
    |gap μ ν n V T| ≤ exp T * B * (∫ r in (0:ℝ)..T, loss K b a ε D M μ ν n r) := by
  obtain ⟨c,hc⟩ := dual_bound h hD hm hμ hν h₀ n hT hM
  have ht : Continuous (fun δ => allowance (loss K b a ε D M μ ν n) c δ B B T) := by
    unfold allowance
    fun_prop
  have he := ge_of_tendsto (ht.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    (b := |gap μ ν n V T|) (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono
      (fun δ hδ => hc δ hδ hv.lower.lower hv))
  simpa [allowance] using he

end KineticCanards.Dual
