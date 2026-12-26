module

public import Statement
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Linarith

/-!
Forward continuation for a locally smooth field with a priori bounds.
The uniform existence time is only needed on a compact ball. The bounds
are required for finite segments, before the global trajectory is built.
-/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace KineticCanards.Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {u : ℝ → E} {p : E} {T : ℝ}

/-- A segment whose parametrization extends differentiably across its endpoints. -/
def Segment (F : E → E) (p : E) (T : ℝ) (u : ℝ → E) : Prop :=
  u 0 = p ∧ ∀ t ∈ Icc 0 T, HasDerivAt u (F (u t)) t

theorem Segment.restrict (hu : Segment F p T u) {t : ℝ} (ht : t ≤ T) :
    Segment F p t u :=
  ⟨hu.1, fun s hs => hu.2 s ⟨hs.1, hs.2.trans ht⟩⟩

theorem Segment.paste {v : ℝ → E} {δ : ℝ} (hu : Segment F p T u)
    (hT : 0 ≤ T) (hv : Segment F (u T) δ v) :
    ∃ w, Segment F p (T + δ) w := by
  let w : ℝ → E := fun t => if t ≤ T then u t else v (t - T)
  have hl : EqOn w u (Iic T) := fun _ ht => ite_eq_left ht
  have hr : EqOn w (fun t => v (t - T)) (Ici T) := by
    intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | h
    · simp [w, hv.1]
    · exact ite_eq_right h.not_ge
  refine ⟨w, (hl (mem_Iic.mpr hT)).trans hu.1, ?_⟩
  intro t ht
  rcases lt_trichotomy t T with h | h | h
  · rw [hl (mem_Iic.mpr h.le)]
    exact (hu.2 t ⟨ht.1, h.le⟩).congr_of_eventuallyEq
      (hl.eventuallyEq_of_mem (Iic_mem_nhds h))
  · subst t
    have h₁ : HasDerivWithinAt w (F (w T)) (Iic T) T := by
      rw [hl (mem_Iic.mpr le_rfl)]
      exact (hu.2 T ⟨hT, le_rfl⟩).hasDerivWithinAt.congr_of_mem
        (fun _ hx => hl hx) le_rfl
    have h₂ : HasDerivWithinAt w (F (w T)) (Ici T) T := by
      have hd := hv.2 (T - T) ⟨by linarith, by linarith [ht.2]⟩
      rw [hr (mem_Ici.mpr le_rfl)]
      exact (hd.comp_sub_const T T).hasDerivWithinAt.congr_of_mem
        (fun _ hx => hr hx) le_rfl
    exact (h₁.union h₂).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · have hd := hv.2 (t - T) ⟨by linarith, by linarith [ht.2]⟩
    rw [hr (mem_Ici.mpr h.le)]
    exact (hd.comp_sub_const t T).congr_of_eventuallyEq
      (hr.eventuallyEq_of_mem (Ici_mem_nhds h))

variable [CompleteSpace E]

theorem uniform_time (hF : ContDiff ℝ 1 F) {s : Set E} (hs : IsCompact s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, ∃ v, Segment F x δ v := by
  apply hs.induction_on (p := fun k => ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ k, ∃ v, Segment F x δ v)
  · exact ⟨1, one_pos, by simp⟩
  · rintro _ _ h ⟨δ, hδ, hv⟩
    exact ⟨δ, hδ, fun x hx => hv x (h hx)⟩
  · rintro _ _ ⟨δ, hδ, hu⟩ ⟨η, hη, hv⟩
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    rintro x (hx | hx)
    · obtain ⟨u, hu'⟩ := hu x hx
      exact ⟨u, hu'.restrict (min_le_left _ _)⟩
    · obtain ⟨v, hv'⟩ := hv x hx
      exact ⟨v, hv'.restrict (min_le_right _ _)⟩
  · intro x _
    obtain ⟨r, hr, δ, hδ, hu⟩ :=
      (hF.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨closedBall x r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr),
      δ / 2, half_pos hδ, ?_⟩
    intro y hy
    obtain ⟨v, h₀, hv⟩ := hu y hy
    exact ⟨v, h₀, fun t ht => hv t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- The compact ball can depend on the initial point but not on the segment length. -/
theorem global [ProperSpace E] (hF : ContDiff ℝ 1 F) (R : ℝ)
    (bound : ∀ T ≥ 0, ∀ u, Segment F p T u → u T ∈ closedBall (0 : E) R) :
    ∃ u : ℝ → E, u 0 = p ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (F (u t)) (Ici 0) t := by
  have hc := isCompact_closedBall (0 : E) R
  obtain ⟨δ, hδ, he⟩ := uniform_time hF hc
  have h0 : ∃ u, Segment F p 0 u := by
    obtain ⟨u, hu, r, hr, hd⟩ :=
      (hF.contDiffAt (x := p)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    exact ⟨u, hu, fun t ht => hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hn (n : ℕ) : ∃ u, Segment F p (n * δ) u := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      have ht : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
      obtain ⟨v, hv⟩ := he _ (bound _ ht _ hu)
      simpa [add_mul] using hu.paste ht hv
  have hex (t : ℝ) : ∃ u, Segment F p (t + 1) u := by
    obtain ⟨n, h⟩ := exists_nat_gt ((t + 1) / δ)
    obtain ⟨u, hu⟩ := hn n
    exact ⟨u, hu.restrict ((div_lt_iff₀ hδ).mp h).le⟩
  choose v hv using hex
  obtain ⟨K, hK⟩ := hF.contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : E) R) hc
  let w : ℝ → E := fun t => v t t
  have agree (t : ℝ) : EqOn w (v t) (Icc 0 (t + 1)) := by
    intro s hs
    have h₁ := (hv s).restrict (show s ≤ s + 1 by linarith)
    have h₂ := (hv t).restrict hs.2
    have eq := ODE_solution_unique_of_mem_Icc_right (a := 0) (b := s)
      (s := fun _ => closedBall (0 : E) R) (v := fun _ => F) (f := v s) (g := v t)
      (fun _ _ => hK) (fun r hr => (h₁.2 r hr).continuousAt.continuousWithinAt)
      (fun r hr => (h₁.2 r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
      (fun r hr => bound r hr.1 _ (h₁.restrict hr.2.le))
      (fun r hr => (h₂.2 r hr).continuousAt.continuousWithinAt)
      (fun r hr => (h₂.2 r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
      (fun r hr => bound r hr.1 _ (h₂.restrict hr.2.le))
      (h₁.1.trans h₂.1.symm)
    exact eq ⟨hs.1, le_rfl⟩
  refine ⟨w, (hv 0).1, ?_⟩
  intro t ht
  have htt : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
  have hd := ((hv t).2 t htt).hasDerivWithinAt (s := Ici 0)
  have hlocal : Icc 0 (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith : t < t + 1))
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem hlocal
    (fun _ hs => agree t hs)) rfl

end KineticCanards.Continuation
