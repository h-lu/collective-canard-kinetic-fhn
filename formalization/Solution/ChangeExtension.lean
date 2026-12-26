module
public import Solution.SignedChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Extend only the derivative and integrate to preserve the origin. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

variable {R : ℝ} {F : Surface}

theorem anti_agree {G : Surface} (hf : ContDiff ℝ ∞ F) (hz : F (σ,0) = 0)
    (hr : 0 ≤ R) (he : ∀ z ∈ Icc (-1:ℝ) R, G (σ,z) = right F (σ,z))
    (hs : s ∈ Icc (-1:ℝ) R) : anti G (σ,s) = F (σ,s) := by
  have hc := (along_smooth (right_smooth hf) σ).continuous
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun t _ => right_deriv hf σ t) (hc.intervalIntegrable _ _)
  rw [hz,sub_zero] at hh
  refine Eq.trans (b := ∫ t in (0:ℝ)..s, right F (σ,t)) ?_ hh
  apply intervalIntegral.integral_congr
  intro z hz
  exact he z (uIcc_subset_Icc ⟨by norm_num,hr⟩ hs hz)

theorem extend (hf : ContDiff ℝ ∞ F) (hz : ∀ σ, F (σ,0) = 0)
    (hr : 0 ≤ R) (hd : ∀ z ∈ Icc (-1:ℝ) R, 0 < right F (0,z)) :
    ∃ C : Change, ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Icc (-1:ℝ) R,
      C.F (σ,z) = F (σ,z) ∧ right C.F (σ,z) = right F (σ,z) := by
  obtain ⟨c,hc,hg⟩ := isCompact_Icc.exists_forall_le'
    (along_smooth (right_smooth hf) 0).continuous.continuousOn hd
  let δ := c/4
  have hd' : 0 < δ := by unfold δ; positivity
  let G := fun p => clip δ (right F p)
  have hs : ContDiff ℝ ∞ G := (clip_smooth δ).comp (right_smooth hf)
  have he (p : ℝ × ℝ) : right (anti G) p = G p :=
    (right_deriv (anti_smooth hs) p.1 p.2).unique (anti_deriv hs p.1 p.2)
  have hb : ∀ p, δ ≤ right (anti G) p := fun p => (clip_lower hd' _).trans_eq (he p).symm
  let C : Change := ⟨anti G,anti_smooth hs,fun _ => by simp [anti],δ,hd',hb⟩
  have hu : ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Icc (-1:ℝ) R, 2*δ < right F (σ,z) := by
    apply uniform_lt isCompact_Icc continuous_const (right_smooth hf).continuous
    intro z hz
    apply lt_of_lt_of_le _ (hg z hz)
    unfold δ
    linarith
  refine ⟨C,?_⟩
  filter_upwards [hu] with σ h
  have he' : ∀ z ∈ Icc (-1:ℝ) R, G (σ,z) = right F (σ,z) :=
    fun z h₁ => clip_eq hd' (h z h₁).le
  exact fun z hz' => ⟨anti_agree hf (hz σ) hr he' hz',(he _).trans (he' _ hz')⟩

theorem smooth_fold (hK : 128 ≤ K) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ᶠ σ in 𝓝 (0:ℝ),
      f σ = Tilt.fold K (σ^2) ∧ Tilt.slope K (σ,f σ) = 0 := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff_ball.mp (Tilt.fold_germ hK)
  obtain ⟨k,hk,_,hm,hi⟩ := EvenDescent.compress hr
  have hs : ContDiff ℝ ∞ (Tilt.signedFold K ∘ k) :=
    contDiff_iff_contDiffAt.mpr fun s => (hh _ (hm s)).1.comp s hk.contDiffAt
  refine ⟨_,hs,?_⟩
  filter_upwards [hi,Tilt.fold_germ hK,Tilt.fold_root hK] with σ he hg hf
  rw [Function.comp_apply,he,Tilt.fold,sqrt_sq_eq_abs]
  refine ⟨?_,(hf.2 _ (Ioo_subset_Icc_self hf.1)).mpr rfl⟩
  rcases le_total 0 σ with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,hg.2]

end KineticCanards.Variance
