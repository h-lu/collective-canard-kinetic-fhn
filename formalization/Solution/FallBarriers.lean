module
public import Solution.FallScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Strict bounds for the square of a descending speed on either side of the midpoint. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L n m η δ ι : ℝ}

namespace Fall
variable (P : Fall L n η) {Y Z : ℝ → ℝ}

include P

theorem wall_force (ht : t ∈ seg) :
    P.rhs t (√(wall n t)) < 100*(n*(1+2*(n*t))) := by
  have hn := P.np
  have hm := mass_pos hn ht.1
  have hg := mul_le_mul_of_nonneg_right P.hu hn.le
  have hv := mul_nonneg hn.le ht.1
  have he := (abs_le.mp (P.slow t ht)).2
  have hf := (abs_le.mp (P.force t ht)).2
  have hb : P.B t+P.G t ≤ 9*n := by linarith only [(P.b t ht).2,hg,he,hn]
  have hh := mul_le_mul hb (P.wall_bound ht) (sqrt_nonneg _) (by positivity)
  have hr := mul_le_mul_of_nonneg_right hg hm.le
  unfold mass at hh hr hf
  unfold rhs constPart linPart
  linarith only [(P.a t ht).2,hh,hr,hf,hn,mul_nonneg hn.le hv]

theorem first_force (ht : t ∈ Icc 0 (1/2)) :
    (1/L)^2*(n*(1+2*(n*t))) < P.rhs t (√(first L n t)) := by
  have hs : t ∈ seg := ⟨ht.1,by linarith [ht.2]⟩
  have hn := P.np
  have hi := P.ip
  have hm := mass_pos hn ht.1
  have hv := mul_nonneg hn.le ht.1
  have hl : 1/L*(n*t) ≤ √(first L n t) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,first]
    exact mul_le_mul_of_nonneg_left (by unfold square mass; nlinarith) (sq_nonneg _)
  obtain ⟨ha,hb⟩ := P.fast t ht
  have hg := (abs_le.mp (P.slow t hs)).1
  have hf := (abs_le.mp (P.force t hs)).1
  have hq : (1/L)^2 ≤ 1/L := by nlinarith [P.iu]
  have hd := mul_le_mul_of_nonneg_right P.budget hn.le
  have hx := mul_le_mul_of_nonneg_right hq hn.le
  have ho : 3*(1/L)*n ≤ P.B t+P.G t := by linarith only [hg,hb,hx,hd,mul_pos hi hn]
  have hh := mul_le_mul ho hl (by positivity) ((by positivity : 0 ≤ 3*(1/L)*n).trans ho)
  have hr := mul_le_mul_of_nonneg_right hd hm.le
  unfold mass at hr hf
  unfold rhs constPart linPart
  linarith only [ha,hh,hr,hf,hx,mul_pos (sq_pos_of_pos hi) hn,
    mul_nonneg (mul_nonneg (sq_nonneg (1/L)) hn.le) hv]

theorem later_size (ht : t ∈ Icc (1/2:ℝ) 1) :
    (1/L)^2/8*square n t ≤ later L n t ∧ later L n t ≤ square n 1 := by
  have hs : t ∈ seg := ⟨by linarith [ht.1],ht.2⟩
  have hm := square_pos P.np zero_lt_one
  have hu : (1/L)^2 ≤ 1 := pow_le_one₀ P.ip.le P.iu
  have hp := mul_nonneg (sq_nonneg (1/L)) hm.le
  unfold later
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (P.square_bounds hs).2 (sq_nonneg (1/L)),
      mul_le_mul_of_nonneg_left ht.2 hp]
  · linarith only [hm,mul_le_mul_of_nonneg_right hu hm.le,mul_le_mul_of_nonneg_left ht.1 hp]

theorem later_force (ht : t ∈ Icc (1/2:ℝ) 1) :
    ((1/L)^2*square n 1/4)*(-1) < P.rhs t (√(later L n t)) := by
  have hs : t ∈ seg := ⟨by linarith [ht.1],ht.2⟩
  have hn := P.np
  have hh := P.hp
  have hm := mass_pos hn zero_le_one
  have ht' : mass n t ≤ mass n 1 := add_le_add_right (mul_le_mul_of_nonneg_left ht.2 hn.le) _
  have hv : √(later L n t) ≤ mass n 1 := by
    refine sqrt_le_iff.mpr ⟨hm.le,(P.later_size ht).2.trans ?_⟩
    unfold square
    linarith only [mul_le_mul_of_nonneg_right
      (show n*1 ≤ mass n 1 by unfold mass; linarith) hm.le]
  have hg := (abs_le.mp (P.slow t hs)).1
  have hf := (abs_le.mp (P.force t hs)).1
  have hd := mul_le_mul_of_nonneg_right P.budget (mul_nonneg hn.le hm.le)
  have hr := mul_le_mul_of_nonneg_left ht' (mul_nonneg hh hn.le)
  have ha := mul_le_mul_of_nonneg_right hg (sqrt_nonneg (later L n t))
  have hb := mul_le_mul_of_nonneg_left hv (mul_nonneg hh hn.le)
  have hc := mul_nonneg (P.b t hs).1 (sqrt_nonneg (later L n t))
  unfold rhs constPart linPart square
  linarith only [ha,hb,hc,hf,hd,hr,(P.a t hs).1,
    mul_pos (sq_pos_of_pos P.ip) (mul_pos hn hm)]

theorem reg_floor (ht : t ∈ seg) :
    (1/(8*L))^2*t ≤ (1/L)^2/8*square n t := by
  have hl := P.lp
  have hu := (P.square_bounds ht).1
  rw [show (1/(8*L))^2 = (1/L)^2/64 by field_simp; ring]
  linarith only [mul_le_mul_of_nonneg_left (show t ≤ square n t by
    nlinarith [P.long,ht.1]) (sq_nonneg (1/L)),mul_nonneg (sq_nonneg (1/L)) ht.1]

end Fall
end KineticCanards.Speed
