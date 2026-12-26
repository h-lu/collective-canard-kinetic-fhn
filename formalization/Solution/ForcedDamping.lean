module
public import Solution.DampingWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Inhomogeneous comparison with a bounded loss in the damping. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L R κ : ℝ}

variable {J H M : ℝ} {F : ℝ → ℝ}

theorem damped_point {x y y' v D W B B' : ℝ}
    (hw : 0 < W) (hw' : W ≤ 1) (hb : 0 ≤ B)
    (hd : D ≤ v+M) (h₀ : 0 ≤ D) (hx : B < x*(W*y)) (hi : |x| = 1)
    (hy : |y'+v*y| ≤ B'+D*B) : x*((W*(-M))*y+W*y') ≤ B' := by
  have h₁ : W*(x*(y'+v*y)) ≤ B'+D*B := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_of_pos hw,abs_mul,hi,one_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans hy
  have h₂ := mul_le_mul_of_nonneg_left hx.le h₀
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hd (hb.trans hx.le)]

namespace Damp
variable (S : Damp L R N κ c)
include S

theorem error_le (ht : t ∈ seg) : error κ N R t ≤ 2 := by
  have hp : 0 < kernel N t := one_div_pos.mpr (S.den_pos ht)
  have he := (S.kernel_range ht).2.trans S.mg_le
  have hh : R ≤ gain L R := by
    unfold gain
    nlinarith [S.large,mul_le_mul_of_nonneg_right
      (show 1 ≤ L^2 by nlinarith [S.large]) S.pos.le,S.pos]
  unfold error
  linarith [(S.layer_bounds ht).2,mul_le_mul_of_nonneg_right hh hp.le]

theorem forced (hf : ContinuousOn F seg) (hJ : 0 ≤ J) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hi : |F 0| ≤ J+H) (he : ∀ t ∈ Ioo (0:ℝ) 1, ∃ v d,
      HasDerivAt F v t ∧ c*drag N t ≤ d+M ∧
      |v+d*F t| ≤ c/16 * (J*source κ N R t + H*drag N t))
    (ht : t ∈ seg) : |F t| ≤ exp M * (J*error κ N R t + H) := by
  let W (t : ℝ) := exp (-M*t)
  let B (t : ℝ) := J*error κ N R t + H
  have hW : Continuous W := by unfold W; fun_prop
  have hb (z : ℝ) (hz : z ∈ seg) : 0 ≤ B z :=
    add_nonneg (mul_nonneg hJ (S.error_pos hz).le) hH
  have hh : |W t * F t| ≤ B t := by
    apply abs_compare (hW.continuousOn.mul hf) ((continuousOn_const.mul
      S.error_cont).add continuousOn_const) _ _ ht
    · change |W 0 * F 0| ≤ J * error κ N R 0 + H
      simp only [W,mul_zero,exp_zero,one_mul]
      refine hi.trans (add_le_add_left (le_mul_of_one_le_right hJ ?_) _)
      have hk : 0 < kernel N 0 := one_div_pos.mpr (S.den_pos (by simp))
      simp [error,layer,(mul_pos S.pos hk).le]
    intro z hz i hix hx
    have hz' := Ioo_subset_Icc_self hz
    obtain ⟨v,d,hd,hc,hr⟩ := he z hz
    have hw : HasDerivAt W (W z*(-M)) z := (hasDerivAt_const_mul (-M)).exp
    refine ⟨_,_,hw.mul hd,((S.rate_deriv hz').const_mul J).add_const H,?_⟩
    have ht' : W z ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hM) hz.1.le)
    refine damped_point (exp_pos _) ht' (hb z hz') hc
      (mul_nonneg S.cp.le (S.drag_nonneg hz')) hx hix (hr.trans ?_)
    linarith only [mul_le_mul_of_nonneg_left (S.barrier_lower hz') hJ,
      mul_nonneg hH (mul_nonneg S.cp.le (S.drag_nonneg hz'))]
  rw [abs_mul,abs_of_pos (show 0 < W t from exp_pos _)] at hh
  have hw := mul_le_mul_of_nonneg_left hh (exp_pos (M*t)).le
  rw [← mul_assoc,show exp (M*t)*W t = 1 by unfold W; rw [← exp_add,neg_mul,add_neg_cancel,exp_zero],
    one_mul] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_of_le_one_right hM ht.2)) (hb _ ht))

end Damp
end KineticCanards.Speed
