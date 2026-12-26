module
public import Solution.PassageFallHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A smooth relative equal-height coordinate, including zero amplitude. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)
variable {K b Rm σ z R L N r A s t e h : ℝ}
variable (P : Physical K b Rm)

def dilation (t : ℝ) := √(clip (1/8) (1+t))
def landing (σ z t : ℝ) := -P.inv (σ,-(P.F (σ,z)*dilation t))
def ratio (p : (ℝ × ℝ) × ℝ) :=
  let x := (p.1.1,-(P.F p.1*dilation p.2))
  P.v p.1*dilation p.2*divided P.inv x

theorem dilation_pos (t : ℝ) : 0 < dilation t :=
  sqrt_pos.mpr ((by norm_num : (0:ℝ) < 1/8).trans_le (clip_lower (by norm_num) _))
theorem dilation_smooth : ContDiff ℝ ∞ dilation :=
  ((clip_smooth _).comp (contDiff_const.add contDiff_id)).sqrt
    fun t => ((by norm_num : (0:ℝ)<1/8).trans_le (clip_lower (by norm_num) _)).ne'

theorem dilation_eq (ht : |t| ≤ 1/2) : dilation t^2 = 1+t := by
  have hh : 2*(1/8) ≤ 1+t := by linarith [(abs_le.mp ht).1]
  rw [dilation,clip_eq (by norm_num) hh,sq_sqrt (by linarith)]

theorem ratio_smooth : ContDiff ℝ ∞ (ratio P) := by
  have hh := P.vs
  have hd := dilation_smooth
  have hi := divided_smooth P.inv_smooth
  have hf := P.smooth
  unfold ratio
  dsimp only
  fun_prop

theorem inv_zero (σ : ℝ) : P.inv (σ,0) = 0 := by
  have h := P.inv_apply σ 0
  simpa only [← P.v_eq,zero_mul] using h

theorem inv_ratio_pos (σ z : ℝ) : 0 < divided P.inv (σ,z) := by
  by_cases h : z = 0
  · subst z
    rw [divided_zero]
    have hd := (right_deriv P.smooth σ _).comp (0:ℝ) (right_deriv P.inv_smooth σ 0)
    have he := hd.unique ((hasDerivAt_id' (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => P.apply_inv σ z))
    exact pos_of_mul_pos_right (zero_lt_one.trans_eq he.symm) (P.deriv_pos _ _).le
  have hh := divided_eq P.inv_smooth σ z
  rw [inv_zero P,sub_zero] at hh
  rcases lt_or_gt_of_ne h with hv|hv
  · have he : P.inv (σ,z) < 0 := (P.inv_mono σ hv).trans_eq (inv_zero P _)
    exact pos_of_mul_neg_right (hh.trans_lt he) hv.le
  have he : 0 < P.inv (σ,z) := (inv_zero P _).symm.trans_lt (P.inv_mono σ hv)
  exact pos_of_mul_pos_right (he.trans_eq hh.symm) hv.le

theorem ratio_pos (p : (ℝ × ℝ) × ℝ) : 0 < ratio P p :=
  mul_pos (mul_pos (P.v_pos _ _) (dilation_pos _)) (inv_ratio_pos P _ _)

theorem ratio_eq (σ z t : ℝ) : z*ratio P ((σ,z),t) = landing P σ z t := by
  have hi := divided_eq P.inv_smooth σ (-(P.F (σ,z)*dilation t))
  rw [inv_zero P,sub_zero] at hi
  unfold ratio landing
  dsimp only
  rw [← mul_assoc,← mul_assoc,P.v_eq]
  linarith only [hi]

theorem landing_pos (σ t : ℝ) (hz : 0 < z) : 0 < landing P σ z t :=
  (mul_pos hz (ratio_pos P _)).trans_eq (ratio_eq P σ z t)

theorem landing_height (σ z t : ℝ) : P.F (σ,-landing P σ z t) = -(P.F (σ,z)*dilation t) := by
  rw [landing,neg_neg,P.apply_inv]

theorem landing_eq (σ z : ℝ) (ht : |t| ≤ 1/2) :
    P.F (σ,-landing P σ z t)^2 = P.F (σ,z)^2*(1+t) := by
  rw [landing_height,neg_sq,mul_pow,dilation_eq ht]

theorem trace_lt (hz : z ∈ Icc 0 Rm) : landing P 0 z 0 < 1 := by
  have hu := P.radius.1
  have hv := P.radius.2
  have hi : P.F (0,z)^2 < P.F (0,-1)^2 := by
    rw [P.cubic P.strong (show z ∈ Icc (-1:ℝ) Rm from ⟨by linarith [hz.1],hz.2⟩),
      P.cubic P.strong (show (-1:ℝ) ∈ Icc (-1:ℝ) Rm from ⟨le_rfl,by linarith⟩)]
    linarith only [mul_pos (sq_pos_of_pos (show 0 < 2-z by linarith [hz.2]))
      (show 0 < z+1 by linarith [hz.1])]
  have hh : P.F (0,-1) < 0 := by
    rw [← P.v_eq]
    linarith [P.v_pos 0 (-1)]
  have ht : P.F (0,-1) < P.F (0,-landing P 0 z 0) := by
    have hx := landing_eq P 0 z (show |(0:ℝ)| ≤ 1/2 by norm_num)
    nlinarith
  have he : (-1:ℝ) < -landing P 0 z 0 := (P.mono _).lt_iff_lt.mp ht
  linarith

theorem landing_lt : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ∀ z ∈ Icc 0 Rm, landing P p.1 z p.2 < 1 := by
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => landing P p.1.1 p.2 p.1.2) := by
    have hf := P.smooth.continuous
    have hi := P.inv_smooth.continuous
    have hd := dilation_smooth.continuous
    unfold landing
    fun_prop
  exact uniform_lt isCompact_Icc hc continuous_const (fun _ hz => trace_lt P hz)

end KineticCanards.Passage
