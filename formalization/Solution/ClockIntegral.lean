module
public import Solution.ClockVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Time integral over an oriented piece and the logarithmic cost of a falling clock. -/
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


def total (f : ℝ → ℝ) := ∫ s in (0:ℝ)..1, f s

namespace total
variable {f g : ℝ → ℝ}

theorem integrable (hf : ContinuousOn f seg) : IntervalIntegrable f volume 0 1 :=
  hf.intervalIntegrable_of_Icc zero_le_one

theorem mono (hf : ContinuousOn f seg) (hg : ContinuousOn g seg) (h : ∀ t ∈ seg, f t ≤ g t) :
    total f ≤ total g :=
  intervalIntegral.integral_mono_on zero_le_one (integrable hf) (integrable hg) h

theorem nonneg (h : ∀ t ∈ seg, 0 ≤ f t) : 0 ≤ total f :=
  intervalIntegral.integral_nonneg zero_le_one h

theorem pos (hf : ContinuousOn f seg) (h : ∀ t ∈ seg, 0 < f t) : 0 < total f :=
  intervalIntegral.integral_pos zero_lt_one hf
    (fun t ht => (h t (Ioc_subset_Icc_self ht)).le) ⟨0,by simp,h 0 (by simp)⟩

theorem abs (f : ℝ → ℝ) : |total f| ≤ total (fun s => |f s|) :=
  intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) zero_le_one

theorem const (a : ℝ) : total (fun _ => a) = a := by simp [total]

theorem mul (a : ℝ) (f : ℝ → ℝ) : total (fun s => a*f s) = a*total f :=
  intervalIntegral.integral_const_mul a f

theorem mul' (f : ℝ → ℝ) (a : ℝ) : total (fun s => f s*a) = total f*a :=
  intervalIntegral.integral_mul_const _ _

theorem add (hf : ContinuousOn f seg) (hg : ContinuousOn g seg) :
    total (fun s => f s+g s) = total f+total g :=
  intervalIntegral.integral_add (integrable hf) (integrable hg)

theorem sub (hf : ContinuousOn f seg) (hg : ContinuousOn g seg) :
    total (fun s => f s-g s) = total f-total g :=
  intervalIntegral.integral_sub (integrable hf) (integrable hg)

theorem flip (j : Stage) (f : ℝ → ℝ) : total (fun s => f (j.root s)) = total f := by
  have h : total (fun s => f (1-s)) = total f := by
    unfold total
    rw [intervalIntegral.integral_comp_sub_left]
    norm_num
  cases j <;> first | rfl | exact h

theorem id : total (fun s => s) = 1/2 := by
  unfold total
  rw [integral_id]
  norm_num

theorem logs (hp : 0 < N) :
    total (fun s => 1/(√N+N*s)) = log (1+√N)/N := by
  have hn (s : ℝ) (hs : s ∈ seg) : 0 < √N+N*s :=
    add_pos_of_pos_of_nonneg (sqrt_pos.mpr hp) (mul_nonneg hp.le hs.1)
  have hh : ContinuousOn (fun s => 1/(√N+N*s)) seg :=
    continuousOn_const.div (by fun_prop) (fun s hs => (hn s hs).ne')
  have hu := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => log (√N+N*s)/N)
    zero_le_one (ContinuousOn.div_const (ContinuousOn.log (by fun_prop)
      (fun s hs => (hn s hs).ne')) _) (fun s hs => ?_) (integrable hh)
  · simp only [total,hu,mul_one,mul_zero,add_zero,← sub_div]
    rw [show √N+N = √N*(1+√N) by nlinarith [sq_sqrt hp.le],
      log_mul (sqrt_pos.mpr hp).ne' (by positivity),add_sub_cancel_left]
  have ht := (hn s (Ioo_subset_Icc_self hs)).ne'
  refine ((((hasDerivAt_const_mul N).const_add (√N)).log ht).div_const N).congr_deriv ?_
  field_simp

end total

theorem Runs.diff {c f g : ℝ → ℝ} (hf : Runs c f g) (hc : ContinuousOn c seg)
    (hg : ContinuousOn g seg) : f 1-f 0 = total (fun s => c s*g s) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf.cont hf.deriv
    (total.integrable (hc.mul hg))).symm

theorem total_root (j : Stage) : total j.root = 1/2 :=
  (total.flip j (fun s => s)).trans total.id

end KineticCanards.Passage
