module
public import Solution.Expectations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real-variable lemmas for passing from right slopes to finite increments
on a closed time domain. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KineticCanards

theorem right_of_error {A F E : ℝ → ℝ} {s d : ℝ} (hf : HasDerivWithinAt F d (Ioi s) s)
    (he : Tendsto E (𝓝[>] s) (𝓝 0))
    (hb : ∀ᶠ t in 𝓝[>] s, |A t - A s - (F t - F s)| ≤ E t * (t-s)) :
    HasDerivWithinAt A d (Ioi s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hf ⊢
  apply tendsto_of_sub_tendsto_zero _ hf
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ he
  filter_upwards [hb,self_mem_nhdsWithin] with t ht hst
  have hp := sub_pos.mpr (mem_Ioi.mp hst)
  rw [Pi.sub_apply,Real.norm_eq_abs,slope_def_field,slope_def_field,← sub_div,abs_div,
    abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr ht

theorem right_integral {B : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hc : ContinuousOn B I) (hs : s ∈ interior I) :
    HasDerivAt (fun t => ∫ r in s..t, B r) (B s) s :=
  intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
    ((hc.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior _ hs)
    (hc.continuousAt (mem_interior_iff_mem_nhds.mp hs))

theorem evolves_of_right {A B : ℝ → ℝ} {I : Set ℝ} (hI : TimeDomain I)
    (ha : ContinuousOn A I) (hb : ContinuousOn B I)
    (hd : ∀ s ∈ interior I, HasDerivWithinAt A (B s) (Ioi s) s) :
    EvolvesOn I A B := by
  have H (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) (hst : s ≤ t) :
      A t - A s = ∫ r in s..t, B r := by
    have hi : Icc s t ⊆ I := hI.interval.out hs ht
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst (ha.mono hi)
      (fun r hr => hd r (mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (Ioo_mem_nhds hr.1 hr.2) (Ioo_subset_Icc_self.trans hi))))
      ((hb.mono hi).intervalIntegrable_of_Icc hst)).symm
  intro s hs t ht
  rcases le_total s t with h|h
  · exact H s hs t ht h
  rw [intervalIntegral.integral_symm,← H t ht s hs h,neg_sub]

structure LinearFP (K b a ε D : ℝ) (m : ℝ → ℝ) (I : Set ℝ) (ν : ℝ → Law) : Prop where
  cont : lawContinuous I ν
  evolves : ∀ V : Plane → ℝ, Test V →
    EvolvesOn I (observable ν V) (applied K b a ε D m ν V)

theorem FP.linear {K b a ε D : ℝ} {I : Set ℝ} {ν : ℝ → Law} (hf : FP K b a ε D I ν)
    (hI : TimeDomain I) {m : ℝ → ℝ} (hm : ∀ t ∈ I, x (ν t) = m t) :
    LinearFP K b a ε D m I ν := by
  refine ⟨hf.1,?_⟩
  intro V hv s hs t ht
  refine (hf.evolves hI hv s hs t ht).trans (intervalIntegral.integral_congr ?_)
  intro u hu
  simp only [applied,observable,hm u (hI.interval.uIcc_subset hs ht hu)]

end KineticCanards
