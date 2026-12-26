module

public import Solution.WeakConstant

/-! Turning a distributional identity into the integral identity at every pair
of times, including the initial time of the half line. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace KineticCanards

structure TimeDomain (I : Set ℝ) : Prop where
  interval : OrdConnected I
  dense : closure (interior I) = I
  openPart : (interior I).Nonempty

theorem TimeDomain.entire : TimeDomain univ :=
  ⟨ordConnected_univ, by simp, by simp⟩

theorem TimeDomain.forward (s : ℝ) : TimeDomain (Ici s) :=
  ⟨ordConnected_Ici, by rw [interior_Ici,closure_Ioi], by rw [interior_Ici]; exact nonempty_Ioi⟩

theorem TimeDomain.closed {I : Set ℝ} (h : TimeDomain I) : IsClosed I :=
  h.dense ▸ isClosed_closure

theorem TimeDomain.extend {I : Set ℝ} (h : TimeDomain I) {A : ℝ → ℝ}
    (ha : ContinuousOn A I) : ∃ F : ℝ → ℝ, Continuous F ∧ EqOn F A I := by
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq h.closed ⟨_,ha.domRestrict⟩
  exact ⟨g,g.continuous,fun t ht => ContinuousMap.congr_fun hg ⟨t,ht⟩⟩

def EvolvesOn (I : Set ℝ) (A B : ℝ → ℝ) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, A t - A s = ∫ x in s..t, B x

theorem weak_time {I : Set ℝ} (hI : TimeDomain I) {A B : ℝ → ℝ}
    (ha : ContinuousOn A I) (hb : ContinuousOn B I)
    (h : ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α → tsupport α ⊆ interior I →
      (∫ t in I, deriv α t * A t + α t * B t) = 0) :
    EvolvesOn I A B := by
  obtain ⟨F,hF,eF⟩ := hI.extend ha
  obtain ⟨G,hG,eG⟩ := hI.extend hb
  have hh : ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α → tsupport α ⊆ interior I →
      (∫ t, deriv α t * F t + α t * G t) = 0 := by
    intro α hα hc hs
    rw [← h α hα hc hs, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := I)
      (f := fun t => deriv α t * F t + α t * G t)]
    · apply setIntegral_congr_fun hI.closed.measurableSet
      intro t ht
      simp only [eF ht,eG ht]
    · intro t ht
      have hsub := hs.trans interior_subset
      rw [zero_off (tsupport_deriv_subset.trans hsub) ht, zero_off hsub ht]
      simp
  have h₁ := weak_primitive isOpen_interior (hI.interval.convex (𝕜 := ℝ)).interior.ordConnected
    hI.openPart hF hG hh
  rw [hI.dense] at h₁
  intro s hs t ht
  rw [← eF ht, ← eF hs,h₁ s hs t ht]
  exact intervalIntegral.integral_congr (eG.mono (hI.interval.uIcc_subset hs ht))

theorem EvolvesOn.deriv {I : Set ℝ} {A B : ℝ → ℝ} (h : EvolvesOn I A B)
    (hb : ContinuousOn B I) {t : ℝ} (ht : t ∈ interior I) : HasDerivAt A (B t) t := by
  have hB := hb.mono interior_subset
  have h₁ := intervalIntegral.integral_hasDerivAt_right
    (IntervalIntegrable.refl (f := B) (a := t) (μ := volume))
    (hB.stronglyMeasurableAtFilter isOpen_interior t ht)
    (hb.continuousAt (mem_interior_iff_mem_nhds.mp ht))
  refine (h₁.add_const (A t)).congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp ht] with x hx
  exact (sub_eq_iff_eq_add.mp (h t (interior_subset ht) x hx))

end KineticCanards
