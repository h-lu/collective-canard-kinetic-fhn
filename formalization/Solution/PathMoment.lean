module
public import Solution.StationaryMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A Lyapunov estimate for the noise-subtracted path, at arbitrary
integer order. All constants here may depend on the positive recovery rate. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace KineticCanards.Moments
open Driven

def energy (ε : ℝ) (p : Plane) := ε*(p 0)^2+(p 1)^2
def costAt (K b a ε M g : ℝ) :=
  ε*(|K| * M + |K-1| * |g| + |g|^3)^2 + ε/b*(a+g)^2

variable {K b ε M a m g : ℝ}

theorem energy_pos (hε : 0 < ε) (p : Plane) : 0 ≤ energy ε p := by unfold energy; positivity

theorem cost_pos (hb : 0 < b) (hε : 0 < ε) (K a M g : ℝ) : 0 ≤ costAt K b a ε M g := by
  unfold costAt
  positivity

theorem input_bound (K : ℝ) (hm : |m| ≤ M) (g : ℝ) :
    |Gibbs.force K m 0 g| ≤ |K| * M + |K-1| * |g| + |g|^3 := by
  unfold Gibbs.force
  rw [sub_zero]
  apply (abs_sub _ _).trans
  have h := abs_sub (K*m) ((K-1)*g)
  rw [abs_mul,abs_mul] at h
  rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  linarith [mul_le_mul_of_nonneg_left hm (abs_nonneg K),pow_nonneg (abs_nonneg g) 3]

theorem drift_le (hr : Driven.Range K b ε) (hb : 0 < b) (hb' : b ≤ 1)
    (hm : |m| ≤ M) (a g : ℝ) (p : Plane) :
    ε*(2*p 0*Gibbs.force K m (p 1) (p 0+g)) + 2*p 1*(ε*(p 0+g+a-b*p 1)) ≤
      -(ε*b)*energy ε p + costAt K b a ε M g := by
  have he := force_difference K m m (p 0+g) (p 1) g 0
  simp only [sub_self,mul_zero,zero_sub,sub_zero,add_sub_cancel_right] at he
  have hl : 1 ≤ friction K (p 0+g) g := by linarith [friction_lower K (p 0+g) g,hr.large]
  have hs := mul_le_mul_of_nonneg_right hl (sq_nonneg (p 0))
  have hu := input_bound K hm g
  have hv := sq_le_sq.mpr (hu.trans (le_abs_self _))
  have hy : 2*p 1*(a+g) ≤ b*(p 1)^2 + (a+g)^2/b := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hb]
    linarith [sq_nonneg (b*p 1-(a+g))]
  have hx : ε*b ≤ 1 := (mul_le_mul hr.slow.2 hb' hb.le zero_le_one).trans_eq (one_mul _)
  have ht : 2*p 0*Gibbs.force K m (p 1) (p 0+g) + 2*p 1*(p 0+g+a-b*p 1) ≤
      -b*energy ε p + (|K| * M + |K-1| * |g| + |g|^3)^2 + (a+g)^2/b := by
    unfold energy
    linarith [congrArg (fun x => p 0*x) he,sq_nonneg (p 0-Gibbs.force K m 0 g),
      mul_le_mul_of_nonneg_right hx (sq_nonneg (p 0))]
  unfold costAt
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left ht hr.slow.1]

end KineticCanards.Moments
