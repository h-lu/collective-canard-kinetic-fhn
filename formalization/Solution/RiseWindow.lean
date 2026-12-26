module
public import Solution.RiseDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Excluding a drop needs control only on a final time interval
of length at most the reciprocal of the feedback margin. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.Rise

variable {S A B : ℝ → ℝ} {R u t T γ : ℝ}

theorem two_wave (hg : 0 < γ) (hR : 0 < R) {s : ℝ} (_hst : s ≤ t)
    (hs : t-s ≤ 1/γ) : wave (γ/2) R t ≤ 2*wave (γ/2) R s := by
  have h : γ/2*(t-s) ≤ 1/2 := by linarith [(le_div_iff₀ hg).mp hs]
  have he : exp (γ/2*(t-s)) ≤ 2 := by
    apply (exp_le_exp.mpr h).trans
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [← wave_ratio _ _ s t,mul_comm 2]
  exact mul_le_mul_of_nonneg_left he (wave_pos hR _ _).le

theorem Drop.impossible (h : Drop S (γ/2) R u t) (hg : 0 < γ) (hR : 0 < R)
    (he : EvolvesOn (Ici 0) A B)
    (hi : ∀ s ≥ 0, ∀ r ≥ 0, IntervalIntegrable B volume s r)
    (ha : ∀ r ∈ Icc u t, t-r ≤ 1/γ → |A r-S r| ≤ wave (γ/2) R r / 16)
    (hb : ∀ r ∈ Icc u t, t-r ≤ 1/γ → 2*γ*wave (γ/2) R r ≤ B r) : False := by
  let s := max u (t-1/γ)
  have hs : s ∈ Icc u t := ⟨le_max_left _ _,max_le h.start.2 (by linarith [one_div_pos.mpr hg])⟩
  have hs' : t-s ≤ 1/γ := by unfold s; linarith [le_max_right u (t-1/γ)]
  have hs₀ := h.start.1.trans hs.1
  have ht₀ := h.below.time
  have hw := wave_pos hR (γ/2) t
  have hl := intervalIntegral.integral_mono_on hs.2
    (intervalIntegrable_const (a := s) (b := t) (c := γ*wave (γ/2) R t))
    (hi s hs₀ t ht₀) (by
      intro r hr
      have hr' := hs.1.trans hr.1
      have hlen : t-r ≤ 1/γ := by linarith [hr.1]
      apply le_trans _ (hb r ⟨hr',hr.2⟩ hlen)
      linarith [mul_le_mul_of_nonneg_left (two_wave hg hR hr.2 hlen) hg.le])
  rw [intervalIntegral.integral_const,smul_eq_mul,← he s hs₀ t ht₀] at hl
  have h₁ := (abs_le.mp (ha s hs hs')).1
  have h₂ := (abs_le.mp (ha t (right_mem_Icc.mpr h.start.2)
    (by linarith [one_div_pos.mpr hg]))).2
  have h₃ := two_wave hg hR hs.2 hs'
  rcases le_total (t-1/γ) u with hsu | hsu
  · have heq : s = u := max_eq_left hsu
    have hu : S s = wave (γ/2) R s := heq.symm ▸ h.peak
    linarith [h.end_eq, mul_nonneg (sub_nonneg.mpr hs.2) (mul_pos hg hw).le]
  · have hd : t-s = 1/γ := by unfold s; rw [max_eq_right hsu]; ring
    rw [hd,← mul_assoc,one_div,inv_mul_cancel₀ hg.ne',one_mul] at hl
    linarith [h.end_eq,h.above s hs,wave_pos hR (γ/2) s]

end KineticCanards.Rise
