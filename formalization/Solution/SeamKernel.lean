module
public import Solution.FallHeightDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two comparison functions for passage from an interior point to a fold. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

namespace Seam
variable {L J H M A B δ : ℝ} {D E F G Y Z : ℝ → ℝ}

structure Window (a c N : ℝ) : Prop where
  left : 0 ≤ a
  right : a < 1
  pos : 0 < c
  small : c ≤ 1
  long : 1 ≤ N
  room : 1/√N ≤ 1-a

def tail (a c N t : ℝ) := exp (-(c*N/4)*((1-a)^2-(1-t)^2))

theorem tail_deriv (a c N t : ℝ) :
    HasDerivAt (tail a c N) (-(c/2)*drag N t*tail a c N t) t := by
  convert! (((((hasDerivAt_id' t).const_sub 1).pow 2).const_sub ((1-a)^2)).const_mul
    (-(c*N/4))).exp using 1
  simp only [tail,drag,Pi.pow_apply]
  ring

theorem tail_le_one (hc : 0 < c) (hn : 0 < N) (ht : t ∈ Icc a 1) :
    tail a c N t ≤ 1 := by
  apply exp_le_one_iff.mpr
  apply mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity))
  exact sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr ht.2)
    (sub_le_sub_left ht.1 _) _)

def decay (a b c : ℝ) := (16/(c*((1-a)^2-(1-b)^2)))^4

theorem tail_bound (hc : 0 < c) (hn : 0 < N) (hab : a < b) (ht : t ∈ Icc b 1) :
    tail a c N t ≤ decay a b c/N^4 := by
  have hq := sub_nonneg.mpr ht.2
  have hr : 0 < (1-a)^2-(1-b)^2 := by nlinarith [ht.1]
  have hs := pow_le_pow_left₀ hq (sub_le_sub_left ht.1 1) 2
  let z := c*N/16*((1-a)^2-(1-b)^2)
  have hz : 0 < z := mul_pos (by positivity) hr
  have he : 4*z ≤ c*N/4*((1-a)^2-(1-t)^2) := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ c*N by positivity)]
  have h₁ : z^4 ≤ exp (c*N/4*((1-a)^2-(1-t)^2)) := by
    refine (pow_le_pow_left₀ hz.le (show z ≤ exp z by linarith [add_one_le_exp z]) 4).trans ?_
    rw [← exp_nat_mul]
    norm_num
    exact he
  rw [tail,neg_mul,exp_neg]
  refine (one_div_le_one_div_of_le (by positivity) h₁ |>.trans_eq (show 1/z^4 =
    decay a b c/N^4 by unfold decay z; field_simp)) |>.trans' (by rw [one_div])

namespace Window
variable (S : Window a c N)
include S

theorem np : 0 < N := zero_lt_one.trans_le S.long
theorem sp : 0 < √N := sqrt_pos.mpr S.np
theorem asub : Icc a 1 ⊆ seg := Icc_subset_Icc_left S.left
theorem dr (ht : t ∈ Icc a 1) : 0 ≤ drag N t := mul_nonneg S.np.le (sub_nonneg.mpr ht.2)
theorem kp (ht : t ∈ Icc a 1) : 0 < kernel N t :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg S.sp (S.dr ht))

theorem ku (ht : t ∈ Icc a 1) : kernel N t ≤ 1/√N :=
  one_div_le_one_div_of_le S.sp (le_add_of_nonneg_right (S.dr ht))

theorem kd (ht : t ∈ Icc a 1) : drag N t*kernel N t ≤ 1 := by
  have hh := add_pos_of_pos_of_nonneg S.sp (S.dr ht)
  change drag N t * (1/(√N+drag N t)) ≤ 1
  rw [mul_one_div,div_le_iff₀ hh]
  linarith only [S.sp]

theorem deriv (ht : t ∈ Icc a 1) :
    HasDerivAt (kernel N) (N*kernel N t^2) t := by
  have hh := add_pos_of_pos_of_nonneg S.sp (S.dr ht)
  convert! (hasDerivAt_const t (1:ℝ)).div
    ((((hasDerivAt_id' t).const_sub 1).const_mul N).const_add (√N)) hh.ne' using 1
  unfold kernel
  rw [div_pow]
  ring

theorem lower (ht : t ∈ Icc a 1) :
    c/4 ≤ N*kernel N t^2 + c*drag N t*kernel N t := by
  have hn := S.np
  have hh := add_pos_of_pos_of_nonneg S.sp (S.dr ht)
  rcases le_total (drag N t) (√N) with he|he
  · have hi := pow_le_pow_left₀ hh.le (show √N+drag N t ≤ 2*√N by linarith) 2
    rw [mul_pow,sq_sqrt hn.le] at hi
    have hu : 1/4 ≤ N*kernel N t^2 := by
      change 1/4 ≤ N*(1/(√N+drag N t))^2
      rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity : 0 < (√N+drag N t)^2)]
      linarith only [hi]
    linarith only [S.small,hu,mul_nonneg (mul_nonneg S.pos.le (S.dr ht)) (S.kp ht).le]
  · have hi : 1/2 ≤ drag N t*kernel N t := by
      change 1/2 ≤ drag N t*(1/(√N+drag N t))
      rw [mul_one_div,le_div_iff₀ hh]
      linarith
    linarith only [mul_le_mul_of_nonneg_left hi S.pos.le,S.pos,
      mul_nonneg hn.le (sq_nonneg (kernel N t))]

end Window
end Seam
end KineticCanards.Speed
