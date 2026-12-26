module
public import Solution.WindowRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two-sided quadratic estimates uniform through the fold. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Tilt
open EvenDescent
variable {K b Rm d D E R : ℝ}

variable {c C : ℝ}

theorem rise_quadratic (hK : 128 ≤ K) (hz : tangent K D 0 = 0)
    (hc : ∀ z ∈ Icc (-1:ℝ) (1/2), bend K D z ∈ Icc c C)
    (e r : ℝ) (he : e = 1 ∨ e = -1)
    (hb : ∀ u ∈ Icc 0 r, e*u ∈ Icc (-1:ℝ) (1/2)) :
    ∀ x ∈ Icc 0 r, ∀ y ∈ Icc 0 r, x ≤ y →
      bounds c C (rise K D (e*y) - rise K D (e*x)) ((y^2-x^2)/2) := by
  let g := fun t => tangent K D (e*t)*e
  have hg (t : ℝ) : HasDerivAt g (bend K D (e*t)) t := by
    convert ((tangent_deriv hK D _).comp t (hasDerivAt_const_mul e)).mul_const e using 1
    · rfl
    rcases he with rfl|rfl <;> ring
  have bg (t : ℝ) (ht : t ∈ Icc 0 r) : g t ∈ Icc (c*t) (C*t) := by
    rcases ht.1.eq_or_lt with h|h
    · rw [← h]; simp [g,hz]
    have hh := continuous_iff_continuousAt.mpr fun u => (hg u).continuousAt
    obtain ⟨z,hm,he'⟩ := exists_hasDerivAt_eq_slope g _ h hh.continuousOn (fun x _ => hg x)
    have hh' := (eq_div_iff (sub_pos.mpr h).ne').mp he'
    rw [show g 0 = 0 by simp [g,hz],sub_zero,sub_zero] at hh'
    obtain ⟨ha,hb'⟩ := hc _ (hb z ⟨hm.1.le,hm.2.le.trans ht.2⟩)
    rw [← hh']
    exact ⟨mul_le_mul_of_nonneg_right ha h.le,mul_le_mul_of_nonneg_right hb' h.le⟩
  let F := fun a t => rise K D (e*t)-a*t^2/2
  have hf (a t : ℝ) : HasDerivAt (F a) (g t - a*t) t := by
    convert ((rise_deriv hK D _).comp t (hasDerivAt_const_mul e)).sub
      ((((hasDerivAt_id' t).pow 2).const_mul a).div_const 2) using 1
    · rfl
    unfold g
    ring
  have hi (a : ℝ) := continuous_iff_continuousAt.mpr fun t => (hf a t).continuousAt
  have hm : MonotoneOn (F c) (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hi _).continuousOn
      (fun t _ => (hf c t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hf c t).deriv]
    exact sub_nonneg.mpr (bg t (interior_subset ht)).1
  have ha : AntitoneOn (F C) (Icc 0 r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hi _).continuousOn
      (fun t _ => (hf C t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hf C t).deriv]
    exact sub_nonpos.mpr (bg t (interior_subset ht)).2
  intro x hx y hy hxy
  have h1 := hm hx hy hxy
  have h2 := ha hx hy hxy
  unfold F at h1 h2
  exact ⟨by linarith,by linarith⟩

theorem Shape.left_height (h : Shape K D Rm) (hK : 128 ≤ K)
    (hc : ∀ z ∈ Icc (-1:ℝ) (1/2), bend K D z ∈ Icc c C)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
    bounds c C (rise K D (-y) - rise K D (-x)) ((y^2-x^2)/2) := by
  simpa only [neg_one_mul] using rise_quadratic hK h.critical hc (-1) 1 (.inr rfl)
    (fun u hu => ⟨by linarith [hu.2],by linarith [hu.1]⟩) x hx y hy hxy

theorem Shape.landing_lower (h : Shape K D Rm) (hK : 128 ≤ K) (hR : R ∈ Ioc 0 Rm)
    (hm : Rm < 2) (h0 : 0 < c) (h₁ : 0 < C)
    (hc : ∀ z ∈ Icc (-1:ℝ) (1/2), bend K D z ∈ Icc c C) :
    R ≤ √(16*C/c)*landing K D R := by
  have hx := hR.1
  have ht : R/4 ∈ Icc (0:ℝ) (1/2) := ⟨by positivity,by linarith [hR.2]⟩
  have hp := (rise_quadratic hK h.critical hc 1 (1/2) (.inl rfl)
    (fun u hu => ⟨by linarith [hu.1],by linarith [hu.2]⟩) 0 (by norm_num) _ ht ht.1).1
  have hu := h.rise_pos_mono hK ⟨ht.1,show R/4 ≤ Rm by linarith [hR.2]⟩
    (Ioc_subset_Icc_self hR) (by linarith : R/4 < R)
  have hl := (h.landing_spec hK hR).1
  have hh := (h.left_height hK hc (by norm_num : (0:ℝ) ∈ Icc 0 1)
    (Ioo_subset_Icc_self hl) hl.1.le).2
  rw [h.landing_eq hK hR] at hh
  simp only [one_mul,mul_zero,neg_zero,rise_at_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hp hh
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) hl.1.le)
  rw [mul_pow,sq_sqrt (by positivity)]
  field_simp
  linarith

end KineticCanards.Tilt
