module
public import Solution.LegData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The inlet weights and the scaled interval on which the speed estimates apply. -/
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

def upLoad (L R N t : ℝ) := 1+N/R*layer (relax L) N t
def downLoad (R N t : ℝ) := N/R*mass N t

structure Range (P : Physical K b Rm) (L R r h : ℝ) (X : Leg) : Prop where
  scales : Scales L R (span r R) (relax L)
  rp : 0 < r
  radius : R ≤ 2
  angle : |X.s| = 1
  bias : |X.bias| ≤ 1
  profile : ∀ t ∈ seg, Profile P L X.σ (X.E/R) (X.z t)
  endpoint : X.E ≤ 2
  cont : ContinuousOn X.J seg
  weak : tolerance L h ≤ Speed.weak L
  lower : 1 ≤ h*span r R
  turn : 2*L*h ≤ margin L
  small : h ≤ 1

structure Up (P : Physical K b Rm) (L R r h : ℝ) (X : Leg) : Prop extends Range P L R r h X where
  force : ∀ t ∈ seg, |X.J t| ≤ h*upLoad L R (span r R) t

structure Down (P : Physical K b Rm) (L R r h : ℝ) (X : Leg) : Prop extends Range P L R r h X where
  force : ∀ t ∈ seg, |X.J t| ≤ h*downLoad R (span r R) t

namespace Range
variable (H : X.Range P L R r h)
include H

theorem large : 4 ≤ L := (H.profile 0 (by simp)).large
theorem lp : 0 < L := H.scales.lp
theorem pos : 0 < R := H.scales.pos
theorem np : 0 < span r R := H.scales.np
theorem hp : 0 < h := pos_of_mul_pos_left (zero_lt_one.trans_le H.lower) H.np.le
theorem ep : 0 < X.E := (div_pos_iff_of_pos_right H.pos).mp (H.profile 0 (by simp)).ep
theorem le : R ≤ L*X.E := by
  have hh := (H.profile 0 (by simp)).elo
  rw [div_le_div_iff₀ H.lp H.pos] at hh
  linarith

theorem hi : 4*X.E ≤ L*R := by
  have hh := (H.profile 0 (by simp)).ehi
  rw [← mul_div_assoc,div_le_iff₀ H.pos] at hh
  exact hh

theorem stiff_eq (t : ℝ) : X.stiff P r t =
    (2*(X.E/R)^2*P.a (X.atPos t))*drag (span r R) t := by
  have := H.pos
  unfold stiff n span drag
  field_simp

theorem span_lower : span r R ≤ L^2 * X.n r := by
  have := H.pos
  have := H.lp
  have := H.ep
  unfold n span
  rw [← mul_pow,← mul_div_assoc]
  exact pow_le_pow_left₀ (div_nonneg H.pos.le H.rp.le)
    (div_le_div_of_nonneg_right H.le H.rp.le) _

theorem nh : 1 ≤ h*L^2*X.n r := by
  linarith only [H.lower,mul_le_mul_of_nonneg_left H.span_lower H.hp.le]

theorem long : 4 ≤ X.n r := by
  have hl := H.lp
  have hh := H.hp
  have hu := H.weak
  rw [Speed.weak,le_div_iff₀ (by positivity),tolerance] at hu
  have hw : 4*h*L^2 ≤ 1 := by
    have hx := mul_le_mul_of_nonneg_left (show L^2 ≤ L^9 by
      exact pow_le_pow_right₀ (by linarith [H.large]) (by decide)) hh.le
    linarith only [hx,hu,show 0 ≤ h*L^2 by positivity]
  have hn : 0 < X.n r := sq_pos_of_pos (div_pos H.ep H.rp)
  linarith only [mul_le_mul_of_nonneg_right hw hn.le,H.nh]

theorem drive_cont : ContinuousOn X.drive seg :=
  continuousOn_const.mul (continuousOn_const.add H.cont)

theorem linear_small (t : ℝ) : |X.linear b t| ≤ X.E := by
  rw [linear,abs_mul,abs_mul,abs_mul,H.angle,abs_of_pos H.ep,abs_of_pos P.bp,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_left P.coupling.2.le H.ep.le]

theorem linear_bound (t : ℝ) : |X.linear b t| ≤ L*R :=
  (H.linear_small t).trans (by linarith [H.hi,H.ep])

theorem drive_le (t : ℝ) : |X.drive t| ≤ 2*X.E*(1+|X.J t|) := by
  rw [drive,abs_mul,abs_mul,abs_mul,abs_neg,H.angle,abs_of_pos H.ep,
    abs_of_pos (by norm_num : (0:ℝ)<2),mul_one]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add_left H.bias _)) (mul_pos two_pos H.ep).le

end Range
end Leg
end KineticCanards.Passage
