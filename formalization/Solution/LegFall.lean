module
public import Solution.LegRise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Specialization of the descending equation with its physical equal-height comparison. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)
variable {K b Rm σ R L N r A s t e h : ℝ}
variable (P : Physical K b Rm)

namespace Leg
variable {P} {X : Leg}

namespace Down
variable (H : X.Down P L R r h)
include H

theorem npos : 0 < X.n r := by linarith [H.long]

theorem tol : tolerance L h ∈ Icc 0 (Speed.weak L) := by
  have := H.lp
  have := H.hp
  exact ⟨by unfold tolerance; positivity,H.weak⟩

theorem stiff_bounds (ht : t ∈ seg) :
    X.stiff P r t ∈ Icc 0 (8*X.n r) ∧ X.baseTerm P r t ∈ Icc 0 (8*X.n r) := by
  have hn := H.npos
  have hx : X.stiff P r t ≤ 8*X.n r := by
    unfold stiff atPos
    linarith only [mul_le_mul_of_nonneg_left (H.profile t ht).turn.2
      (mul_nonneg hn.le (sub_nonneg.mpr ht.2)),mul_nonneg hn.le ht.1]
  have hp : 0 ≤ X.stiff P r t := mul_nonneg
    (mul_nonneg (mul_pos two_pos hn).le (sub_nonneg.mpr ht.2)) (P.a_pos _).le
  refine ⟨⟨hp,hx⟩,mul_nonneg hp (P.b_pos _ _).le,?_⟩
  unfold baseTerm stiff ref atPos
  linarith only [mul_le_mul_of_nonneg_left (H.profile t ht).load.2
    (mul_nonneg hn.le (sub_nonneg.mpr ht.2)),mul_nonneg hn.le ht.1]

theorem fast (ht : t ∈ Icc 0 (1/2)) :
    4*(1/L)*X.n r ≤ X.baseTerm P r t ∧ 4*(1/L)*X.n r ≤ X.stiff P r t := by
  have hs : t ∈ seg := ⟨ht.1,by linarith [ht.2]⟩
  have hn := H.npos
  have hh (x : ℝ) (hx : 4/L ≤ x) : 4*(1/L)*X.n r ≤ 2*X.n r*(1-t)*x := by
    have hp := div_pos (show (0:ℝ) < 4 by norm_num) H.lp
    rw [← mul_div_assoc,mul_one]
    linarith only [mul_le_mul_of_nonneg_left hx hn.le,
      mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hn.le (hp.trans_le hx).le)]
  rw [baseTerm,stiff,ref,mul_assoc (2*X.n r*(1-t))]
  exact ⟨hh _ (H.profile t hs).load.1,hh _ (H.profile t hs).turn.1⟩

theorem force_le (ht : t ∈ seg) :
    |X.drive t| ≤ tolerance L h*X.n r*mass (X.n r) t := by
  have hl := H.lp
  have hp := H.hp
  have hn := H.npos
  have hr := H.pos
  have hu := H.np
  have hm := mass_ge hn ht.1
  have hv := mass_pos hu ht.1
  have hq : mass (span r R) t ≤ L^2*mass (X.n r) t := by
    unfold mass
    linarith only [show 1 ≤ L^2 by nlinarith [H.large],
      mul_le_mul_of_nonneg_right H.span_lower ht.1]
  have hg : |X.drive t| ≤ 4 + L*h*span r R*mass (span r R) t := by
    refine (H.drive_le t).trans ?_
    have hh := mul_le_mul_of_nonneg_left (H.force t ht) H.ep.le
    unfold downLoad at hh
    have hk := mul_le_mul_of_nonneg_right (show 2*X.E ≤ L*R by linarith [H.hi,H.ep])
      (show 0 ≤ h*(span r R/R*mass (span r R) t) by positivity)
    rw [show L*R*(h*(span r R/R*mass (span r R) t)) =
      L*h*span r R*mass (span r R) t by field_simp] at hk
    linarith only [H.endpoint,hh,hk]
  have hh := mul_le_mul H.span_lower hq hv.le (by positivity)
  have hx : 1 ≤ L^5*h*X.n r*mass (X.n r) t := by
    have hb : L^2 ≤ L^5 := pow_le_pow_right₀ (by linarith [H.large]) (by decide)
    have hy := mul_le_mul_of_nonneg_right hb (mul_pos hp hn).le
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hy,H.nh]) hm
  unfold tolerance
  linarith only [hg,mul_le_mul_of_nonneg_left hh (mul_pos hl hp).le,hx]

theorem linear_le (t : ℝ) : |-X.linear b t| ≤ tolerance L h*X.n r := by
  have hx := mul_le_mul_of_nonneg_right
    (show L^2 ≤ L^5 from pow_le_pow_right₀ (by linarith [H.large]) (by decide))
    (mul_pos H.hp H.npos).le
  rw [abs_neg]
  unfold tolerance
  linarith only [H.linear_small t,H.endpoint,hx,H.nh]

def equation (H : X.Down P L R r h) : Fall L (X.n r) (tolerance L h) where
  A := X.baseTerm P r
  B := X.stiff P r
  F := X.drive
  G := fun t => -X.linear b t
  large := H.scales.large
  long := H.long
  small := H.tol
  ca := ((X.stiff_cont P r).mul (X.ref_cont P)).continuousOn
  cb := (X.stiff_cont P r).continuousOn
  cf := H.drive_cont
  cg := by unfold linear; exact continuousOn_const
  a := fun _ ht => (H.stiff_bounds ht).2
  b := fun _ ht => (H.stiff_bounds ht).1
  fast := fun _ ht => H.fast ht
  force := fun _ ht => H.force_le ht
  slow := fun _ _ => H.linear_le _
  regular := fun t _ => by rw [abs_neg]; linarith only [H.linear_small t,H.endpoint,H.large]

theorem solution : H.equation.Solution (X.falling P r) := pick_spec H.equation.exists_solution

theorem turn_eq : Turn (X.riseA P r) (X.fallB P r) (X.falling P r) := H.solution

theorem predicted_deriv (t : ℝ) : HasDerivAt (X.predicted P r) (X.stiff P r t/2) t := by
  have hs : X.s^2 = 1 := by rw [← sq_abs,H.angle,one_pow]
  have hu := (right_deriv P.smooth X.σ _).comp t (X.z_deriv t)
  convert! (((hu.pow 2).const_sub (P.F (X.atPos 0)^2)).div_const (r^2)) using 1
  simp only [Function.comp_apply,show (2:ℕ)-1=1 from rfl,pow_one,Nat.cast_ofNat]
  rw [show 2*P.F (X.σ,X.z t)*(right P.F (X.σ,X.z t)* -(X.s*X.E)) =
    P.jv (X.σ,X.z t)* -(X.s*X.E) by unfold Chart.jv; ring,P.factor_tangent]
  unfold stiff atPos z n span
  rw [div_pow]
  linear_combination -(X.E^2 * (1-t) * P.a (X.σ,X.s*X.E*(1-t)) / r^2) * hs

theorem height : H.equation.Height (X.predicted P r) :=
  ⟨by simp [predicted],fun t _ => (H.predicted_deriv t).continuousAt.continuousWithinAt,
   fun t _ => H.predicted_deriv t⟩

end Down
end Leg
end KineticCanards.Passage
