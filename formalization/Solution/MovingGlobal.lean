module
public import Solution.MovingField
import Mathlib.Tactic.Linarith

/-! Global paths by continuation on successive compact time intervals. -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace KineticCanards.Moving

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → E} {p : E}

theorem Local.segment (hf : Local F) (h : Bounded F p) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u, Segment F p T u := by
  obtain ⟨R,hR⟩ := h T hT
  obtain ⟨δ,hδ,hstep⟩ := hf.step T (max ‖p‖ R)
  have h₀ : ∃ u, Segment F p 0 u := by
    obtain ⟨v,hv,hd⟩ := hstep 0 (left_mem_Icc.mpr hT) p (le_max_left _ _)
    exact ⟨v,hv,fun t ht => hd t ⟨ht.1, by linarith [ht.2]⟩⟩
  have hn (n : ℕ) : ∃ u, Segment F p (min T (n*δ)) u := by
    induction n with
    | zero => simpa [min_eq_right hT] using h₀
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      by_cases he : T ≤ n*δ
      · rw [min_eq_left he] at hu
        exact ⟨u,hu.restrict (min_le_left _ _)⟩
      rw [min_eq_right (le_of_not_ge he)] at hu
      have ht : (n:ℝ)*δ ∈ Icc 0 T := ⟨by positivity,le_of_not_ge he⟩
      obtain ⟨v,hv,hd⟩ := hstep _ ht _ ((hR _ ht _ hu).trans (le_max_right _ _))
      obtain ⟨w,hw⟩ := hu.paste ht.1 hv hd
      refine ⟨w,hw.restrict ((min_le_right _ _).trans ?_)⟩
      simp [add_mul]
  obtain ⟨n,hn'⟩ := exists_nat_gt (T/δ)
  simpa only [min_eq_left ((div_lt_iff₀ hδ).mp hn').le] using hn n

omit [CompleteSpace E] in
theorem Local.agree (hf : Local F) (h : Bounded F p) {T : ℝ} (hT : 0 ≤ T)
    {u v : ℝ → E} (hu : Segment F p T u) (hv : Segment F p T v) : EqOn u v (Icc 0 T) := by
  obtain ⟨R,hR⟩ := h T hT
  obtain ⟨_,K,hK,_⟩ := hf T R
  have hB (t : ℝ) (ht : t ∈ Ico 0 T) {w} (hw : Segment F p T w) :
      w t ∈ closedBall 0 R := by
    rw [mem_closedBall,dist_zero_right]
    exact hR _ (Ico_subset_Icc_self ht) w (hw.restrict ht.2.le)
  apply ODE_solution_unique_of_mem_Icc_right (s := fun _ => closedBall (0:E) R) (v := F)
    (K := K)
    _ (fun r hr => (hu.2 r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hu.2 r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr => hB r hr hu)
    (fun r hr => (hv.2 r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hv.2 r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr => hB r hr hv) (hu.1.trans hv.1.symm)
  intro t ht
  exact (hK t ⟨by linarith [ht.1],by linarith [ht.2]⟩).1

theorem Local.global (hf : Local F) (h : Bounded F p) :
    ∃ u, Solves F p u := by
  have hex (t : ℝ) : ∃ u, Segment F p (max t 0 + 1) u :=
    hf.segment h (by linarith [le_max_right t 0])
  choose v hv using hex
  let w := fun t => v t t
  have hagree (t : ℝ) : EqOn w (v t) (Icc 0 (max t 0 + 1)) := by
    intro s hs
    have h₁ := (hv s).restrict (show s ≤ max s 0 + 1 by linarith [le_max_left s 0])
    exact hf.agree h hs.1 h₁ ((hv t).restrict hs.2) ⟨hs.1,le_rfl⟩
  refine ⟨w,(hv 0).1,?_⟩
  intro t ht
  have hl : t < max t 0 + 1 := by linarith [le_max_left t 0]
  have hd := ((hv t).2 t ⟨ht,hl.le⟩).hasDerivWithinAt (s := Ici 0)
  have hlocal : Icc 0 (max t 0 + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    inter_mem_nhdsWithin _ (Iic_mem_nhds hl)
  exact hd.congr_of_eventuallyEq (eventually_of_mem hlocal (fun _ hs => hagree t hs)) rfl

end KineticCanards.Moving
