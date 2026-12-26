module
public import Solution.ClockLoad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The derivative bound in physical time, including the two different turn scales. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)
variable {K b Rm σ R L N r A s t e h : ℝ}
variable {P : Physical K b Rm}

open Stage
variable {X : Leg} {j : Stage}


structure Gentle (c w : ℝ → ℝ) : Prop where
  cont : ContinuousOn w seg
  pos : ∀ s ∈ seg, 0 < w s
  slow : ∀ s ∈ middle, ∃ v, HasDerivAt w v s ∧ |v| ≤ 30*c s*w s

namespace Leg.Piece
variable (H : X.Piece P j r L R h)
include H

theorem gentle {G : ℝ → ℝ} (hc : ContinuousOn G seg) (hp : ∀ t ∈ seg, 0 < G t)
    (hd : ∀ t ∈ piece, ∃ v, HasDerivAt G v t ∧
      |v| * (r^2*X.velocity P j r t) ≤ 30*X.E*G t)
    (he : 0 < e) : Gentle (X.pace P j r) (fun s => e*G (j.coord s)) := by
  refine ⟨continuousOn_const.mul (hc.comp j.coord_cont.continuousOn (fun _ ht => j.coord_mem ht)),
    fun _ hs => mul_pos he (hp _ (j.coord_mem hs)),fun s hs => ?_⟩
  have ht := j.coord_pos hs
  obtain ⟨v,hv,hu⟩ := hd _ ht
  refine ⟨_,((hv.comp s (j.coord_deriv s)).const_mul e),?_⟩
  have hp' := H.pos (Ioo_subset_Icc_self hs)
  have hh : |j.dir| = 1 := by cases j <;> norm_num [dir]
  simp only [abs_mul,abs_of_pos he,abs_of_pos (j.root_pos hs),hh,mul_one,abs_of_pos (two_pos : (0:ℝ)<2)]
  have hm := H.pace_mul (Ioo_subset_Icc_self hs)
  have hi := mul_le_mul_of_nonneg_left hu hp'.le
  apply le_of_mul_le_mul_left _ H.range.ep
  linarith only [mul_le_mul_of_nonneg_left hi he.le,congrArg (fun z => e*|v| * z) hm]

theorem first : Gentle (X.pace P j r) (j.weight₁ R r) := by
  have ha := H.range
  refine H.gentle (j.size₁_cont _).continuousOn (fun t ht =>
    zero_lt_one.trans_le (j.first_bounds ha.scales ht).1) (fun t ht => ?_) (sq_pos_of_pos ha.rp)
  unfold size₁
  cases hj : j.rising
  · simp only [velocity,sqVelocity,hj,Bool.false_eq_true,↓reduceIte]
    exact ⟨_,(hasDerivAt_const_mul _).const_add 1,by
      rw [abs_of_pos ha.np]; exact (H.down hj).growth (Ioc_subset_Icc_self ht)⟩
  simp only [↓reduceIte]
  exact ⟨0,hasDerivAt_const _ _,by simp [ha.ep.le]⟩

theorem second : Gentle (X.pace P j r) (j.weight₂ L R r) := by
  have ha := H.range
  refine H.gentle (j.size₂_cont ha.scales) (fun t ht => ?_) (fun t ht => ?_) (pow_pos ha.rp _)
  · have hb := j.load_bounds ha.scales ha.radius ht
    exact zero_lt_one.trans_le (hb.1.trans hb.2.1)
  have hv := div_pos ha.np ha.pos
  have hz := Ioc_subset_Icc_self ht
  unfold size₂
  cases hj : j.rising
  · simp only [velocity,sqVelocity,hj,Bool.false_eq_true,↓reduceIte,Leg.downLoad]
    have hd : HasDerivAt (mass (span r R)) (span r R) t := (hasDerivAt_const_mul _).const_add 1
    refine ⟨_,((hd.const_mul _).const_add 1),?_⟩
    rw [abs_of_pos (mul_pos hv ha.np)]
    change _ * (_*X.down P r t) ≤ _
    linarith only [ha.ep,mul_le_mul_of_nonneg_left ((H.down hj).growth hz) hv.le]
  simp only [velocity,sqVelocity,hj,↓reduceIte,Leg.upLoad]
  have hd := (H.up hj).tame.window.layer_deriv hz
  refine ⟨_,((hd.const_mul _).const_add 1),?_⟩
  rw [abs_mul,abs_of_pos hv]
  change _ * (_*X.up P r t) ≤ _
  linarith only [ha.ep,mul_le_mul_of_nonneg_left ((H.up hj).loss hz) hv.le]

end Leg.Piece
end KineticCanards.Passage
