module
public import Solution.SpeedSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Positive squared speeds and the removable velocity factor at a turning point. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {A B Y : ℝ → ℝ}
scoped notation "piece" => (Ioc (0:ℝ) 1)

structure Turn (A B : ℝ → ℝ) (Y : ℝ → ℝ) : Prop where
  zero : Y 0 = 0
  first : 0 < A 0
  pos : ∀ t ∈ piece, 0 < Y t
  deriv : ∀ t ∈ seg, HasDerivAt Y (A t+B t*√(Y t)) t

theorem Start.turn (h : Start A B d Y) (hd : 0 < d) (ha : 0 < A 0)
    (hl : ∀ t ∈ seg, d^2*t ≤ Y t) : Turn A B Y := by
  refine ⟨h.zero,ha,fun t ht => (mul_pos (sq_pos_of_pos hd) ht.1).trans_le
    (hl t (Ioc_subset_Icc_self ht)),fun t ht => ?_⟩
  simpa only [root_exact (hl t ht)] using h.deriv t ht

def speed (Y : ℝ → ℝ) (t : ℝ) := √(Y t)
def factor (Y : ℝ → ℝ) (t : ℝ) := √(dslope Y 0 t)

namespace Turn
variable (h : Turn A B Y)
include h

theorem nonneg (ht : t ∈ seg) : 0 ≤ Y t := by
  rcases ht.1.eq_or_lt with he | he
  · rw [← he,h.zero]
  · exact (h.pos _ ⟨he,ht.2⟩).le

theorem start_deriv : HasDerivAt Y (A 0) 0 := by
  simpa only [h.zero,sqrt_zero,mul_zero,add_zero] using h.deriv 0 (by simp)

theorem cont : ContinuousOn Y seg := fun _ ht => (h.deriv _ ht).continuousAt.continuousWithinAt

theorem speed_cont : ContinuousOn (speed Y) seg := h.cont.sqrt

theorem speed_zero : speed Y 0 = 0 := by rw [speed,h.zero,sqrt_zero]
theorem speed_pos (ht : t ∈ piece) : 0 < speed Y t := sqrt_pos.mpr (h.pos _ ht)
theorem speed_sq (ht : t ∈ seg) : speed Y t ^ 2 = Y t := sq_sqrt (h.nonneg ht)

theorem speed_deriv (ht : t ∈ piece) :
    HasDerivAt (speed Y) ((A t + B t * speed Y t)/(2*speed Y t)) t :=
  (h.deriv t (Ioc_subset_Icc_self ht)).sqrt (h.pos t ht).ne'

theorem factor_cont : ContinuousOn (factor Y) seg := by
  apply ContinuousOn.sqrt
  intro t ht
  rcases eq_or_ne t 0 with rfl|hn
  · exact (continuousAt_dslope_same.mpr h.start_deriv.differentiableAt).continuousWithinAt
  exact (continuousWithinAt_dslope_of_ne hn).mpr (h.cont t ht)

theorem factor_zero : factor Y 0 = √(A 0) := by rw [factor,dslope_same,h.start_deriv.deriv]

theorem factor_pos (ht : t ∈ seg) : 0 < factor Y t := by
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,h.factor_zero]
    exact sqrt_pos.mpr h.first
  rw [factor,dslope_of_ne Y he.ne',slope_def_field,h.zero,sub_zero,sub_zero]
  exact sqrt_pos.mpr (div_pos (h.pos _ ⟨he,ht.2⟩) he)

theorem factor_eq (ht : t ∈ seg) : √t * factor Y t = speed Y t := by
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,sqrt_zero,zero_mul,h.speed_zero]
  rw [factor,dslope_of_ne Y he.ne',slope_def_field,h.zero,sub_zero,sub_zero,
    ← sqrt_mul he.le,mul_div_cancel₀ _ he.ne']
  rfl

theorem lower : ∃ c > 0, ∀ t ∈ seg, c*√t ≤ speed Y t := by
  obtain ⟨c,hc,hl⟩ := isCompact_Icc.exists_forall_le' h.factor_cont
    (fun _ ht => h.factor_pos ht)
  exact ⟨c,hc,fun t ht => by rw [mul_comm,← h.factor_eq ht]; gcongr; exact hl _ ht⟩

end Turn
end KineticCanards.Speed
