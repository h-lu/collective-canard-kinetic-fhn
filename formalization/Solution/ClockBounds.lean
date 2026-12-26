module
public import Solution.ClockIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Constant, weighted, and integrated comparisons for the common time scale. -/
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


def slowPace (j : Stage) (R N s : ℝ) := 2*R/divisor j N s

theorem slow_cont (j : Stage) (R : ℝ) (hn : 0 < N) : ContinuousOn (slowPace j R N) seg :=
  continuousOn_const.div (divisor_cont j hn).continuousOn (fun _ hs => (divisor_pos j hn hs).ne')

theorem divisor_bounds (j : Stage) (hn : 1 ≤ N) (hs : s ∈ seg) :
    1 ≤ divisor j N s ∧ divisor j N s ≤ 2*N := by
  have hp : 0 < N := by linarith
  have hh := one_le_sqrt.mpr hn
  have hu : √N ≤ N := by nlinarith [sq_sqrt hp.le]
  have ht := j.root_mem hs
  unfold divisor
  split
  · have hv := (one_div_pos.mpr (sqrt_pos.mpr hp)).trans_le (le_max_left _ (j.root s))
    rw [le_div_iff₀ hv,one_mul]
    refine ⟨max_le ((div_le_iff₀ (sqrt_pos.mpr hp)).mpr (by linarith)) ht.2,?_⟩
    exact (one_div_le_one_div_of_le (one_div_pos.mpr (sqrt_pos.mpr hp)) (le_max_left _ _)).trans
      (by rw [one_div_one_div]; linarith)
  exact ⟨hh.trans (le_add_of_nonneg_right (mul_nonneg hp.le ht.1)),
    by nlinarith [ht.2]⟩

theorem slow_bounds (j : Stage) (hp : 0 < R) (hn : 1 ≤ N) (hs : s ∈ seg) :
    R/N ≤ slowPace j R N s ∧ slowPace j R N s ≤ 2*R := by
  have hi := divisor_bounds j hn hs
  have hN := zero_lt_one.trans_le hn
  unfold slowPace
  exact ⟨le_trans (le_of_eq (by field_simp))
    (div_le_div_of_nonneg_left (by positivity) (divisor_pos j hN hs) hi.2),
    div_le_self (by positivity) hi.1⟩

theorem slow_weight (j : Stage) (hp : 0 < R) (hn : 1 ≤ N) (hs : s ∈ seg) :
    slowPace j R N s*j.size₁ N (j.coord s) ≤ 2*R := by
  have ht := j.root_mem hs
  have hN := zero_lt_one.trans_le hn
  have hu : j.size₁ N (j.coord s) ≤ divisor j N s := by
    cases he : j.rising
    · simp only [size₁,he,Bool.false_eq_true,↓reduceIte,mass,coord,divisor]
      exact add_le_add (one_le_sqrt.mpr hn)
        (mul_le_mul_of_nonneg_left (sq_le ht.1 ht.2) hN.le)
    simpa [size₁,he] using (divisor_bounds j hn hs).1
  unfold slowPace
  exact (mul_le_mul_of_nonneg_left hu (div_nonneg (by positivity) (divisor_pos j hN hs).le)).trans_eq
    (div_mul_cancel₀ _ (divisor_pos j hN hs).ne')

theorem slow_up (hj : j.rising = true) (hp : 0 < R) (hn : 0 < N) :
    R ≤ total (slowPace j R N) := by
  have hc : Continuous j.root := continuous_iff_continuousAt.mpr fun s =>
    (j.root_deriv s).continuousAt
  have hi : ∀ s ∈ seg, 2*R*j.root s ≤ slowPace j R N s := by
    intro s _
    rw [slowPace,divisor,ite_eq_left hj,div_div_eq_mul_div,div_one]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hm := total.mono (f := fun s => 2*R*j.root s) (continuousOn_const.mul hc.continuousOn) (slow_cont j R hn) hi
  rw [total.mul,total_root] at hm
  linarith

theorem slow_down (hj : j.rising = false) (R : ℝ) (hn : 0 < N) :
    total (slowPace j R N) = 2*R*(log (1+√N)/N) := by
  have he : slowPace j R N = fun s => 2*R*(1/(√N+N*j.root s)) := by
    ext s
    simp [slowPace,divisor,hj,div_eq_mul_inv]
  rw [he,total.mul,total.flip j (fun s => 1/(√N+N*s)),total.logs hn]

end KineticCanards.Passage
