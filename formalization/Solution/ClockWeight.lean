module
public import Solution.PieceClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Positive weights shared by compared pieces. Both agree across turns and crossings. -/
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


namespace Stage

def size₁ (j : Stage) (N t : ℝ) := if j.rising then 1 else mass N t
def size₂ (j : Stage) (L R N t : ℝ) :=
  if j.rising then Leg.upLoad L R N t else 1+Leg.downLoad R N t

def weight₁ (j : Stage) (R r s : ℝ) := r^2*j.size₁ (span r R) (j.coord s)
def weight₂ (j : Stage) (L R r s : ℝ) := r^4*j.size₂ L R (span r R) (j.coord s)

theorem load_bounds (j : Stage) (H : Scales L R N (relax L)) (hR : R ≤ 2) (ht : t ∈ seg) :
    1 ≤ j.load L R N t ∧ j.load L R N t ≤ j.size₂ L R N t ∧
      j.size₂ L R N t ≤ 2*j.load L R N t := by
  have hp := H.pos
  have hn := H.np
  have ha := (H.layer_bounds ht).1
  have hb := H.long
  have hc : 1 ≤ N/R := (le_div_iff₀ hp).mpr (by linarith)
  have hd : 1 ≤ mass N t := le_add_of_nonneg_right (mul_nonneg hn.le ht.1)
  have he := one_le_mul_of_one_le_of_one_le hc hd
  have hf : 0 ≤ N/R*layer (relax L) N t := by positivity
  unfold load size₂ Leg.upLoad Leg.downLoad
  split <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem first_bounds (j : Stage) (H : Scales L R N (relax L)) (ht : t ∈ seg) :
    1 ≤ j.size₁ N t ∧ j.size₁ N t ≤ 1+N := by
  have hn := H.np
  unfold size₁ mass
  split
  · exact ⟨le_rfl,le_add_of_nonneg_right hn.le⟩
  exact ⟨le_add_of_nonneg_right (mul_nonneg hn.le ht.1),by nlinarith [ht.2]⟩

theorem square_size (j : Stage) (H : Scales L R N (relax L)) (hR : R ≤ 2) (ht : t ∈ seg) :
    j.size₁ N t^2 ≤ 4*j.size₂ L R N t := by
  have h := j.load_bounds H hR ht
  have hm := j.first_bounds H ht
  cases hj : j.rising
  · simp only [size₁,size₂,hj,Bool.false_eq_true,↓reduceIte,Leg.downLoad] at hm ⊢
    have hu : mass N t ≤ 4*(N/R) := by
      rw [← mul_div_assoc,le_div_iff₀ H.pos]
      nlinarith [hm.1,hm.2,H.long]
    linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ mass N t by linarith [hm.1])]
  rw [size₁,ite_eq_left hj]
  linarith [h.1,h.2.1]

theorem sizes (j : Stage) (H : Scales L R (span r R) (relax L)) (hr : 0 < r)
    (hR : R ≤ 2) (hs : s ∈ seg) :
    r^2 ≤ j.weight₁ R r s ∧ j.weight₁ R r s ≤ r^2+R^2 ∧
      j.weight₁ R r s^2 ≤ 4*j.weight₂ L R r s := by
  have ht := j.coord_mem hs
  have hm := j.first_bounds H ht
  unfold weight₁ weight₂
  refine ⟨le_mul_of_one_le_right (by positivity) hm.1,
    (mul_le_mul_of_nonneg_left hm.2 (sq_nonneg _)).trans_eq ?_,?_⟩
  · unfold span
    field_simp
  rw [mul_pow,← pow_mul,show (2:ℕ)*2 = 4 by decide]
  linarith only [mul_le_mul_of_nonneg_left (j.square_size H hR ht) (show 0 ≤ r^4 by positivity)]

theorem size₁_cont (j : Stage) (N : ℝ) : Continuous (j.size₁ N) := by
  unfold size₁ mass
  split <;> fun_prop

theorem size₂_cont (j : Stage) (H : Scales L R N (relax L)) :
    ContinuousOn (j.size₂ L R N) seg := by
  have hk := H.rate
  have hn := H.np
  unfold size₂ Leg.upLoad Leg.downLoad mass layer
  split
  · apply continuousOn_const.add
    exact continuousOn_const.mul (continuousOn_const.div (by fun_prop)
      (fun t ht => by have := ht.1; positivity))
  fun_prop

end Stage
end KineticCanards.Passage
