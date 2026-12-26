module
public import Solution.Continuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Continuation for nonautonomous equations, with constants local to a
finite time interval. This version admits a merely continuous driver.
-/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace KineticCanards.Moving

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {u : ℝ → E} {p : E} {T : ℝ}

def Segment (F : ℝ → E → E) (p : E) (T : ℝ) (u : ℝ → E) : Prop :=
  u 0 = p ∧ ∀ t ∈ Icc 0 T, HasDerivAt u (F t (u t)) t

def Local (F : ℝ → E → E) : Prop :=
  ∀ T R : ℝ, ∃ L K : ℝ≥0, (∀ t ∈ Icc (-1) (T+1),
    LipschitzOnWith K (F t) (closedBall 0 R) ∧ ∀ x ∈ closedBall 0 R, ‖F t x‖ ≤ L) ∧
    ∀ x : E, Continuous (fun t => F t x)

def Bounded (F : ℝ → E → E) (p : E) : Prop :=
  ∀ T ≥ 0, ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ u, Segment F p t u → ‖u t‖ ≤ R

def Solves (F : ℝ → E → E) (p : E) (u : ℝ → E) : Prop :=
  u 0 = p ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (F t (u t)) (Ici 0) t

theorem Segment.restrict (hu : Segment F p T u) {t : ℝ} (ht : t ≤ T) :
    Segment F p t u :=
  ⟨hu.1, fun s hs => hu.2 s ⟨hs.1,hs.2.trans ht⟩⟩

theorem Segment.paste {v : ℝ → E} {δ : ℝ} (hu : Segment F p T u)
    (hT : 0 ≤ T) (hv : v T = u T)
    (hd : ∀ t ∈ Icc T (T+δ), HasDerivAt v (F t (v t)) t) :
    ∃ w, Segment F p (T+δ) w := by
  let w := fun t => if t ≤ T then u t else v t
  have hl : EqOn w u (Iic T) := fun _ ht => ite_eq_left ht
  have hr : EqOn w v (Ici T) := by
    intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | h
    · simp [w,hv]
    · exact ite_eq_right h.not_ge
  refine ⟨w,(hl (mem_Iic.mpr hT)).trans hu.1,?_⟩
  intro t ht
  rcases lt_trichotomy t T with h | h | h
  · rw [hl (mem_Iic.mpr h.le)]
    exact (hu.2 t ⟨ht.1,h.le⟩).congr_of_eventuallyEq
      (hl.eventuallyEq_of_mem (Iic_mem_nhds h))
  · subst t
    have h₁ : HasDerivWithinAt w (F T (w T)) (Iic T) T := by
      rw [hl (mem_Iic.mpr le_rfl)]
      exact (hu.2 T ⟨hT,le_rfl⟩).hasDerivWithinAt.congr_of_mem (fun _ h => hl h) le_rfl
    have h₂ : HasDerivWithinAt w (F T (w T)) (Ici T) T := by
      rw [hr (mem_Ici.mpr le_rfl)]
      exact (hd T ⟨le_rfl,ht.2⟩).hasDerivWithinAt.congr_of_mem (fun _ h => hr h) le_rfl
    exact (h₁.union h₂).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [hr (mem_Ici.mpr h.le)]
    exact (hd t ⟨h.le,ht.2⟩).congr_of_eventuallyEq
      (hr.eventuallyEq_of_mem (Ici_mem_nhds h))

variable [CompleteSpace E]

theorem Local.step (hf : Local F) (T R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 T, ∀ x : E, ‖x‖ ≤ R →
      ∃ v : ℝ → E, v t = x ∧ ∀ s ∈ Icc t (t+δ), HasDerivAt v (F s (v s)) s := by
  obtain ⟨L,K,h,hc⟩ := hf T (R+1)
  let e := 1 / ((L:ℝ)+1)
  have hL := L.coe_nonneg
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 1 := by
    unfold e
    exact div_le_self zero_le_one (by linarith)
  have hmul : (L:ℝ)*e ≤ 1 := by
    unfold e
    rw [mul_one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨e/2,half_pos he,?_⟩
  intro t ht x hx
  let t₀ : Icc (t-e) (t+e) := ⟨t,by constructor <;> linarith⟩
  have hs : Icc (t-e) (t+e) ⊆ Icc (-1) (T+1) :=
    Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2])
  have hb : closedBall x (↑(1:ℝ≥0)) ⊆ closedBall 0 (R+1) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    rw [mem_closedBall,NNReal.coe_one] at hz
    have hh := dist_triangle z x 0
    rw [dist_zero_right,dist_zero_right] at hh
    linarith
  have hp : IsPicardLindelof F t₀ x 1 0 L K := by
    refine ⟨fun s h' => (h s (hs h')).1.mono hb,fun z _ => (hc z).continuousOn,
      fun s h' z hz => (h s (hs h')).2 z (hb hz),?_⟩
    simp [t₀,hmul]
  obtain ⟨v,hv,hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨v,hv,?_⟩
  intro s hs'
  have h₁ : t-e < s := by linarith [hs'.1]
  have h₂ : s < t+e := by linarith [hs'.2]
  exact (hd s ⟨h₁.le,h₂.le⟩).hasDerivAt (Icc_mem_nhds h₁ h₂)

end KineticCanards.Moving
