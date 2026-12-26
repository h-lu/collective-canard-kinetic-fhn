module
public import Solution.BinaryLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A common exponential moment bound for centered discrete laws, including arbitrary starting depth. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}


def vscale (r : ℝ) := if r = 0 then 1 else r
theorem vscale_pos (hr : 0 ≤ r) : 0 < vscale r := by
  unfold vscale
  split
  · exact zero_lt_one
  exact lt_of_le_of_ne hr (Ne.symm ‹r ≠ 0›)

def uCost (p : Plane) := cosh (p 0)
def vCost (r : ℝ) (p : Plane) := cosh (vscale r*p 1/4)

structure Safe (r : ℝ) (X : Cloud Plane) : Prop where
  U : X.avg uCost ≤ budget
  V : X.avg (vCost r) ≤ budget

def move (K b r σ x j h : ℝ) (p : Plane) (a : ℝ) :=
  point (shiftU h K σ x j (p 0) (r*p 1)+a*√(2*h)) (shiftV h b r (p 0) (p 1))

theorem cosh_noise (hh : h ∈ Icc 0 (1/64)) : cosh (√(2*h)) ≤ 1+2*h := by
  have he := cosh_le_exp_half_sq (√(2*h))
  rw [sq_sqrt (by linarith [hh.1]),mul_div_cancel_left₀ _ two_ne_zero] at he
  refine he.trans ((exp_bound_div_one_sub_of_interval hh.1 (by linarith [hh.2])).trans ?_)
  rw [div_le_iff₀ (by linarith [hh.2])]
  nlinarith [hh.1,hh.2]

theorem cost_step (hK : 128 ≤ K) (hh : h ∈ Icc 0 (1/64)) (hj : |j| ≤ 1)
    (b r σ x : ℝ) (p : Plane) :
    (uCost (move K b r σ x j h p 1)+uCost (move K b r σ x j h p (-1)))/2 ≤
      ((1+2*h)/(1+64*h))*(uCost p+32*h*(vCost r p+cosh 1)) := by
  have hv : cosh (r*p 1/4) ≤ vCost r p := by
    unfold vCost vscale
    split
    · subst r
      simp
    exact le_rfl
  have ht := hh.1
  simp only [uCost,move,point_zero,one_mul,neg_one_mul,← sub_eq_add_neg,cosh_add,cosh_sub,
    add_add_sub_cancel,add_self_div_two]
  have hi := shift_cosh hK ht hj σ x (p 0) (r*p 1)
  refine (mul_le_mul hi (cosh_noise hh) (cosh_pos _).le ((cosh_pos _).le.trans hi)).trans ?_
  refine le_trans (b := ((1+2*h)/(1+64*h))*(cosh (p 0)+32*h*(cosh (r*p 1/4)+cosh 1)))
    (le_of_eq (by ring)) ?_
  gcongr

namespace Safe
variable {X : Cloud Plane} (H : Safe r X)
include H

omit H in
theorem zero (r : ℝ) : Safe r (.pure 0) := by
  constructor <;> simp only [Cloud.avg,uCost,vCost,PiLp.zero_apply,mul_zero,zero_div,cosh_zero]
    <;> linarith [budget_lower]

theorem step (hK : 128 ≤ K) (hb : b ∈ Icc (1/4) 1) (hr : r ∈ Icc 0 1)
    (hh : h ∈ Icc 0 (1/64)) (hj : |j| ≤ 1) (σ x : ℝ) :
    Safe r (X.step (move K b r σ x j h)) := by
  have ht := hh.1
  constructor
  · rw [Cloud.avg_step]
    refine (X.mono (cost_step hK hh hj b r σ x)).trans ?_
    rw [Cloud.mul,Cloud.add,Cloud.mul,Cloud.add,Cloud.const]
    refine (mul_le_mul_of_nonneg_left (add_le_add H.U
      (mul_le_mul_of_nonneg_left (add_le_add H.V le_rfl) (by positivity))) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),budget]
    have ha : 0 ≤ h*cosh 1 := mul_nonneg ht (cosh_pos _).le
    linarith only [ha,mul_le_mul_of_nonneg_right hh.2 ha]
  rw [Cloud.avg_step]
  have he (p : Plane) :
      (vCost r (move K b r σ x j h p 1)+vCost r (move K b r σ x j h p (-1)))/2 ≤
        (1-h*r^2*b)*vCost r p+(h*r^2*b)*uCost p := by
    simp only [move,vCost,uCost,point_one,add_self_div_two]
    unfold vscale
    split
    · subst r
      simp [shiftV]
    exact shiftV_cosh hb hr ⟨ht,by linarith [hh.2]⟩ _ _
  refine (X.mono he).trans ?_
  rw [Cloud.add,Cloud.mul,Cloud.mul]
  have hp : 0 ≤ b := by linarith [hb.1]
  have hn := (mul_le_of_le_one_left hp
    ((mul_le_of_le_one_left (sq_nonneg r) (show h ≤ 1 by linarith [hh.2])).trans
      (pow_le_one₀ hr.1 hr.2))).trans hb.2
  exact (add_le_add (mul_le_mul_of_nonneg_left H.V (sub_nonneg.mpr hn))
    (mul_le_mul_of_nonneg_left H.U (by positivity))).trans_eq (by ring)

end Safe
end KineticCanards.Response
