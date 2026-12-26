module
public import Solution.ClockBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A rational drift step for the centered voltage. The saturation will disappear in the limit. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}


def damp (K σ x u : ℝ) := K-1+x^2+σ*x*u+σ^2*u^2/3
def sat (j : ℝ) := max (-1) (min 1 j)
def driftU (K σ x j u z : ℝ) := -damp K σ x u*u-j-z
def shiftU (h K σ x j u z : ℝ) := (u-h*(j+z))/(1+h*damp K σ x u)
def shiftV (h b r u v : ℝ) := v+h*(r*u-r^2*b*v)
def budget := 2*cosh 1

theorem damp_ge (hK : 128 ≤ K) (σ x u : ℝ) : 127 ≤ damp K σ x u := by
  unfold damp
  linarith [sq_nonneg (2*x+σ*u),sq_nonneg (σ*u)]

theorem secant (hK : 128 ≤ K) (σ x j u v z : ℝ) :
    (u-v)*(driftU K σ x j u z-driftU K σ x j v z) ≤ -127*(u-v)^2 := by
  have he : 127 ≤ K-1+x^2+σ*x*(u+v)+σ^2/3*(u^2+u*v+v^2) := by
    linarith [sq_nonneg (2*x+σ*(u+v)),sq_nonneg (σ*(u-v))]
  unfold driftU damp
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (u-v))]

theorem sat_cont : Continuous sat := by unfold sat; fun_prop
theorem sat_bound (j : ℝ) : |sat j| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem sat_eq (hj : |j| ≤ 1) : sat j = j :=
  by rw [sat,min_eq_right (abs_le.mp hj).2,max_eq_right (abs_le.mp hj).1]

theorem budget_lower : 2 ≤ budget := by
  unfold budget
  linarith [one_le_cosh (1:ℝ)]

theorem convex_cosh {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (he : a+d = 1) (u v : ℝ) :
    cosh (a*u+d*v) ≤ a*cosh u+d*cosh v := by
  have hp := convexOn_exp.2 (mem_univ u) (mem_univ v) ha hd he
  have hn := convexOn_exp.2 (mem_univ (-u)) (mem_univ (-v)) ha hd he
  simp only [smul_eq_mul,mul_neg,← neg_add] at hp hn
  rw [cosh_eq,cosh_eq,cosh_eq]
  linarith

theorem input_cosh (hj : |j| ≤ 1) (z : ℝ) :
    cosh (-(j+z)/64) ≤ (cosh (z/4)+cosh 1)/2 := by
  have hh := convex_cosh (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) |z/4| 1
  rw [cosh_abs] at hh
  refine le_trans (cosh_le_cosh.mpr ?_) (hh.trans_eq (by ring))
  rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 64),abs_of_nonneg (show 0 ≤ 1/2*|z/4|+1/2*1 by positivity),
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith [abs_add_le j z,abs_nonneg z]

theorem shift_cosh (hK : 128 ≤ K) (hh : 0 ≤ h) (hj : |j| ≤ 1) (σ x u z : ℝ) :
    cosh (shiftU h K σ x j u z) ≤
      (cosh u+32*h*(cosh (z/4)+cosh 1))/(1+64*h) := by
  have hq := damp_ge hK σ x u
  have h₀ : 0 < 1+64*h := by positivity
  have he : 1+64*h ≤ 1+h*damp K σ x u := by nlinarith
  have hp := convex_cosh (one_div_pos.mpr h₀).le
    (show 0 ≤ 64*h/(1+64*h) by positivity) (by field_simp) u (-(j+z)/64)
  refine le_trans (cosh_le_cosh.mpr ?_) (hp.trans ?_)
  · rw [shiftU,show 1/(1+64*h)*u+64*h/(1+64*h)*(-(j+z)/64) =
        (u-h*(j+z))/(1+64*h) by ring,abs_div,abs_div,abs_of_pos (h₀.trans_le he),abs_of_pos h₀]
    exact div_le_div_of_nonneg_left (abs_nonneg _) h₀ he
  have hb := mul_le_mul_of_nonneg_left (input_cosh hj z) (show 0 ≤ 64*h/(1+64*h) by positivity)
  exact (add_le_add le_rfl hb).trans_eq (by ring)

theorem shiftV_cosh (hb : b ∈ Icc (1/4) 1) (hr : r ∈ Icc 0 1) (hh : h ∈ Icc 0 1)
    (u v : ℝ) : cosh (r*shiftV h b r u v/4) ≤
      (1-h*r^2*b)*cosh (r*v/4)+(h*r^2*b)*cosh u := by
  have hp : 0 < b := by linarith [hb.1]
  have ht := mul_nonneg (mul_nonneg hh.1 (sq_nonneg r)) hp.le
  have hm := (mul_le_of_le_one_left hp.le
    ((mul_le_of_le_one_left (sq_nonneg r) hh.2).trans (pow_le_one₀ hr.1 hr.2))).trans hb.2
  have he : r*shiftV h b r u v/4 =
      (1-h*r^2*b)*(r*v/4)+(h*r^2*b)*(u/(4*b)) := by
    unfold shiftV
    field_simp
    ring
  rw [he]
  refine (convex_cosh (sub_nonneg.mpr hm) ht (by ring) _ _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (cosh_le_cosh.mpr ?_) ht))
  rw [abs_div,abs_of_pos (by positivity : 0 < 4*b)]
  exact div_le_self (abs_nonneg _) (by linarith [hb.1])

end KineticCanards.Response
