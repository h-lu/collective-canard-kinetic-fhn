module
public import Solution.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniqueness despite the singular divided difference at zero speed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {A B Y Z : ℝ → ℝ}

theorem sqrt_barrier {F : ℝ → ℝ} (hf : ContinuousOn F seg) (h₀ : F 0 ≤ 0)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, 0 < F t → ∃ v, HasDerivAt F v t ∧ √t*v ≤ c*F t)
    (ht : t ∈ seg) : F t ≤ 0 := by
  let W (z : ℝ) := exp ((-2*c)*√z)
  have h : F t*W t ≤ 0 := by
    apply upper (hf.mul (show Continuous W by unfold W; fun_prop).continuousOn)
      (mul_nonpos_of_nonpos_of_nonneg h₀ (exp_pos _).le) _ ht
    intro z hz h
    have hp := sqrt_pos.mpr hz.1
    have hw : 0 < W z := exp_pos _
    obtain ⟨v,hv,he⟩ := hd z hz (pos_of_mul_pos_left h hw.le)
    have hd' : HasDerivAt W (W z*(-c/√z)) z := by
      convert! (((hasDerivAt_id' z).sqrt hz.1.ne').const_mul (-2*c)).exp using 1
      unfold W
      ring
    refine ⟨_,hv.mul hd',?_⟩
    have ha := mul_le_mul_of_nonneg_right he hw.le
    field_simp
    linarith
  exact nonpos_of_mul_nonpos_left h (exp_pos _)

theorem Turn.le (h : Turn A B Y) (g : Turn A B Z) (hb : ContinuousOn B seg)
    (ht : t ∈ seg) : Y t ≤ Z t := by
  obtain ⟨d,hd,hm⟩ := h.lower
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  apply sub_nonpos.mp
  refine sqrt_barrier (c := C/d) (F := Y-Z) (h.cont.sub g.cont)
    (by simp [h.zero,g.zero]) ?_ ht
  intro z hz hp
  have hs := Ioo_subset_Icc_self hz
  have hv := (h.deriv _ hs).sub (g.deriv _ hs)
  refine ⟨_,hv,?_⟩
  have h₁ : 0 ≤ speed Y z-speed Z z := sub_nonneg.mpr (sqrt_le_sqrt (sub_pos.mp hp).le)
  have h₂ : d*√z ≤ speed Y z+speed Z z := (hm z hs).trans
    (le_add_of_nonneg_right (sqrt_nonneg _))
  have h₃ : B z ≤ C := (le_abs_self _).trans (hC _ hs)
  have h₄ : d*√z*B z ≤ C*(speed Y z+speed Z z) := by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ d*√z) |>.trans
      (mul_le_mul_of_nonneg_right h₂ ((norm_nonneg _).trans (hC _ hs)))
  have he := mul_le_mul_of_nonneg_right h₄ h₁
  rw [mul_assoc C,← sq_sub_sq,h.speed_sq hs,g.speed_sq hs] at he
  rw [Pi.sub_apply,div_mul_eq_mul_div,le_div_iff₀ hd]
  unfold speed at he
  linarith

theorem Turn.unique (h : Turn A B Y) (g : Turn A B Z) (hb : ContinuousOn B seg) :
    EqOn Y Z seg := fun _ ht => le_antisymm (h.le g hb ht) (g.le h hb ht)

end KineticCanards.Speed
