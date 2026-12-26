module
public import Solution.TraversalEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An oriented square coordinate resolves the singular time element at every turn. -/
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


scoped notation "middle" => (Ioo (0:ℝ) 1)

structure Runs (c f g : ℝ → ℝ) : Prop where
  cont : ContinuousOn f seg
  deriv : ∀ t ∈ middle, HasDerivAt f (c t*g t) t

namespace Stage

def dir : Stage → ℝ
  | dR | uL => 1
  | dL | uR => -1

def pm (j : Stage) : ℝ := if j.rising then 1 else -1
def root : Stage → ℝ → ℝ
  | dR | uL => fun s => s
  | dL | uR => fun s => 1-s
def coord (j : Stage) (s : ℝ) := j.root s ^ 2

theorem abs_pm (j : Stage) : |j.pm| = 1 := by cases j <;> norm_num [pm,rising]
theorem neg_dir (j : Stage) : -j.sign*j.dir = j.pm := by cases j <;> norm_num [dir,pm,rising,sign]
theorem neg_sign (j : Stage) : j.pm*j.dir = -j.sign := by cases j <;> norm_num [dir,pm,rising,sign]
theorem root_deriv (j : Stage) (s : ℝ) : HasDerivAt j.root j.dir s := by
  cases j <;> first | exact hasDerivAt_id' s | exact (hasDerivAt_id' s).const_sub 1

theorem coord_deriv (j : Stage) (s : ℝ) : HasDerivAt j.coord (2*j.root s*j.dir) s := by
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using! (j.root_deriv s).pow 2

theorem root_mem (j : Stage) (hs : s ∈ seg) : j.root s ∈ seg := by
  obtain ⟨h₁,h₂⟩ := hs
  cases j <;> simp only [root,mem_Icc] <;> constructor <;> linarith

theorem coord_mem (j : Stage) (hs : s ∈ seg) : j.coord s ∈ seg :=
  ⟨sq_nonneg _,pow_le_one₀ (j.root_mem hs).1 (j.root_mem hs).2⟩

theorem root_pos (j : Stage) (hs : s ∈ middle) : 0 < j.root s := by
  cases j <;> first | exact hs.1 | exact sub_pos.mpr hs.2

theorem coord_pos (j : Stage) (hs : s ∈ middle) : j.coord s ∈ piece :=
  ⟨sq_pos_of_pos (j.root_pos hs),(j.coord_mem (Ioo_subset_Icc_self hs)).2⟩

theorem coord_cont (j : Stage) : Continuous j.coord :=
  continuous_iff_continuousAt.mpr fun s => (j.coord_deriv s).continuousAt

theorem coord_onto (j : Stage) (ht : t ∈ seg) : ∃ s ∈ seg, j.coord s = t := by
  have hp := sqrt_nonneg t
  have hu := sqrt_le_one.mpr ht.2
  have he := sq_sqrt ht.1
  cases j <;> first
   | exact ⟨√t,⟨hp,hu⟩,he⟩
   | exact ⟨1-√t,⟨by linarith,by linarith⟩,by simp [coord,root,he]⟩

end Stage

namespace Leg
variable (P : Physical K b Rm) (X : Leg) (j : Stage) (r : ℝ)

def sqVelocity := if j.rising then X.rising P r else X.falling P r
def mult := if j.rising then X.riseB P r else X.fallB P r
def velocity := speed (X.sqVelocity P j r)
def acc (t : ℝ) := X.riseA P r t+X.mult P j r t*X.velocity P j r t
def height (j : Stage) (s : ℝ) := X.z (j.coord s)
def pace (s : ℝ) := 2*X.E/(r^2*factor (X.sqVelocity P j r) (j.coord s))
def rate (s : ℝ) := j.pm*r^2*X.velocity P j r (j.coord s)
def change (s : ℝ) := -X.s*r^4/(2*X.E)*X.acc P j r (j.coord s)

structure Piece (L R h : ℝ) : Prop where
  angle : X.s = j.sign
  good : if j.rising then X.Up P L R r h else X.Down P L R r h

namespace Piece
variable {P X j r} (H : X.Piece P j r L R h)
include H
theorem up (hj : j.rising = true) : X.Up P L R r h := by simpa [hj] using H.good
theorem down (hj : j.rising = false) : X.Down P L R r h := by simpa [hj] using H.good

theorem range : X.Range P L R r h := by
  cases he : j.rising
  · exact (H.down he).toRange
  exact (H.up he).toRange

theorem turn : Turn (X.riseA P r) (X.mult P j r) (X.sqVelocity P j r) := by
  cases he : j.rising
  · simpa only [mult,sqVelocity,he,Bool.false_eq_true,↓reduceIte] using! (H.down he).turn_eq
  simpa only [mult,sqVelocity,he,↓reduceIte] using! (H.up he).turn_eq

theorem pos (hs : s ∈ seg) : 0 < X.pace P j r s := by
  have ha := H.range.ep
  have hb := H.range.rp
  have hc := H.turn.factor_pos (j.coord_mem hs)
  unfold pace
  positivity

theorem continuous : ContinuousOn (X.pace P j r) seg :=
  continuousOn_const.div (continuousOn_const.mul
    (H.turn.factor_cont.comp j.coord_cont.continuousOn (fun _ ht => j.coord_mem ht)))
      (fun _ ht => mul_ne_zero (sq_pos_of_pos H.range.rp).ne'
        (H.turn.factor_pos (j.coord_mem ht)).ne')

theorem velocity_eq (hs : s ∈ seg) : X.velocity P j r (j.coord s) =
    j.root s * factor (X.sqVelocity P j r) (j.coord s) := by
  rw [velocity,← H.turn.factor_eq (j.coord_mem hs)]
  congr 1
  exact sqrt_sq (j.root_mem hs).1

theorem pace_mul (hs : s ∈ seg) :
    X.pace P j r s*(r^2*X.velocity P j r (j.coord s)) = 2*X.E*j.root s := by
  rw [pace,H.velocity_eq hs]
  have hr := H.range.rp
  have hf := H.turn.factor_pos (j.coord_mem hs)
  field_simp

theorem position : Runs (X.pace P j r) (X.height j) (X.rate P j r) := by
  refine ⟨(continuous_iff_continuousAt.mpr fun t =>
    (X.z_deriv t).continuousAt).comp j.coord_cont |>.continuousOn,fun t ht => ?_⟩
  have hd := (X.z_deriv _).comp t (j.coord_deriv t)
  refine hd.congr_deriv ?_
  rw [rate,H.angle,show _ = _ from
    (show X.pace P j r t*(j.pm*r^2*X.velocity P j r (j.coord t)) =
      j.pm*(X.pace P j r t*(r^2*X.velocity P j r (j.coord t))) by ring),
    H.pace_mul (Ioo_subset_Icc_self ht),← j.neg_dir]
  ring

theorem acceleration : Runs (X.pace P j r) (X.rate P j r) (X.change P j r) := by
  refine ⟨continuousOn_const.mul (H.turn.speed_cont.comp j.coord_cont.continuousOn
    (fun _ ht => j.coord_mem ht)),fun t ht => ?_⟩
  have hd := (H.turn.speed_deriv (j.coord_pos ht)).comp t (j.coord_deriv t)
  refine (hd.const_mul (j.pm*r^2)).congr_deriv ?_
  change j.pm*r^2*(X.acc P j r (j.coord t)/(2*X.velocity P j r (j.coord t)) *
    (2*j.root t*j.dir)) = _
  rw [H.velocity_eq (Ioo_subset_Icc_self ht),pace,change,H.angle,← j.neg_sign]
  have hf := H.turn.factor_pos (j.coord_mem (Ioo_subset_Icc_self ht))
  have hr := H.range.rp
  have he := H.range.ep
  have hp := j.root_pos ht
  field_simp

end Piece
end Leg
end KineticCanards.Passage
