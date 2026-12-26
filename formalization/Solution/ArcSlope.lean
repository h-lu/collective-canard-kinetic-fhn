module
public import Solution.FibreRoot
public import Solution.ArcRange
import Mathlib.Tactic.Linarith

/-!
One radius and one feedback constant work for all arcs at fixed margin,
even as the diffusivity and the lower end of the radius range go to zero.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace KineticCanards.Tilt

variable {K b Rm Dmax : ℝ}

theorem Window.tangent_cont (h : Window K b Dmax Rm) (hK : 128 ≤ K)
    (S : Set ℝ) : ContinuousOn (fun p : ℝ × ℝ => tangent K p.1 p.2) (Icc 0 Dmax ×ˢ S) := by
  have hf : ContinuousOn (fun p : ℝ × ℝ => fold K p.1) (Icc 0 Dmax ×ˢ S) :=
    h.smooth.continuousOn.comp continuous_fst.continuousOn (fun _ h => h.1)
  exact (slope_smooth hK).continuous.comp_continuousOn
    ((Real.continuous_sqrt.comp continuous_fst).continuousOn.prodMk
      (hf.add continuous_snd.continuousOn))

theorem Window.arc_slopes (h : Window K b Dmax Rm) (hK : 128 ≤ K) {d : ℝ} (hd : 0 < d) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1/2 ∧ ∀ D ∈ Icc 0 Dmax,
      (∀ z ∈ Icc (-1) (-d/2), 2*K*γ ≤ -tangent K D z) ∧
      (∀ z ∈ Icc (d/2) Rm, 2*K*γ ≤ tangent K D z) := by
  obtain ⟨l,hl,hL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le'
    (h.tangent_cont hK (Icc (-1) (-d/2))).neg (a := 0)
    (fun p hp => neg_pos.mpr ((h.shape _ hp.1).tangent_neg hK
      ⟨hp.2.1, hp.2.2.trans_lt (by linarith)⟩))
  obtain ⟨u,hu,hU⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le'
    (h.tangent_cont hK (Icc (d/2) Rm)) (a := 0)
    (fun p hp => (h.shape _ hp.1).tangent_pos hK
      ⟨(half_pos hd).trans_le hp.2.1,hp.2.2⟩)
  have hK₂ : 0 < 2*K := by linarith
  let γ := min (1/2) (min l u / (2*K))
  have hγ : 2*K*γ ≤ min l u := (le_div_iff₀' hK₂).mp (min_le_right _ _)
  refine ⟨γ, lt_min (by norm_num) (div_pos (lt_min hl hu) hK₂),min_le_left _ _,fun D hD => ?_⟩
  exact ⟨fun z hz => (hγ.trans (min_le_left _ _)).trans (hL (D,z) ⟨hD,hz⟩),
    fun z hz => (hγ.trans (min_le_right _ _)).trans (hU (D,z) ⟨hD,hz⟩)⟩

theorem Window.regular_arcs (h : Window K b Dmax Rm) (hK : 128 ≤ K)
    {A : Family} (hg : A.g = geometry K b Dmax) {d : ℝ} (hd : 0 < d) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ D ∈ Icc 0 Dmax, ∀ a R u v m : ℝ, ∀ side : Side,
      A.g.star a ∈ Icc 0 Dmax → R ∈ Ioc 0 Rm → A.interiorArc side a R u v d →
      m - fold K D ∈ Icc u v → Gibbs.Regular side K D m γ (d/6) := by
  obtain ⟨γ,hγ,hγ',H⟩ := h.arc_slopes hK hd
  refine ⟨γ,hγ,fun D hD a R u v m s ha hR hA hm => ⟨hγ,hγ',by positivity,?_⟩⟩
  intro x hx
  have ht : tangent K D (x-fold K D) = slope K (Real.sqrt D,x) := by
    simp [tangent]
  rw [← ht]
  have h' := hA.2
  cases s with
  | left =>
    change -A.g.L (A.g.star a) R + d ≤ u ∧ v ≤ -d at h'
    have hl : A.g.L (A.g.star a) R < 1 := by
      rw [show A.g.L (A.g.star a) R = landing K (A.g.star a) R by rw [hg]; rfl]
      exact ((h.shape _ ha).landing_spec hK hR).1.2
    rw [Side.orientation,neg_one_mul]
    exact (H D hD).1 _ ⟨by linarith [h'.1,hx.1,hm.1],by linarith [h'.2,hx.2,hm.2]⟩
  | middle =>
    change d ≤ u ∧ v ≤ R-d at h'
    rw [Side.orientation,one_mul]
    exact (H D hD).2 _ ⟨by linarith [h'.1,hx.1,hm.1],by linarith [h'.2,hx.2,hm.2,hR.2]⟩

end KineticCanards.Tilt
