module
public import Solution.DriftIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Logarithmic duration of a fall, uniform even at the smallest admissible radius. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Circuit
open Variance Speed Passage Passage.Stage Response
open EvenDescent (right right_smooth right_deriv)


variable {K b Rm L A ρ s t : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {j : Stage} {n : ℕ}


def delay (N : ℝ) := (1+log (1+√N))/N
def loss (R r : ι → ℝ) (i : ι) := delay (count R r i)
def slow (j : Stage) (R r : ι → ℝ) (i : ι) := slowPace j (R i) (count R r i)

theorem delay_pos {N : ℝ} (h : 0 < N) : 0 < delay N :=
  div_pos (by linarith [log_nonneg (le_add_of_nonneg_right (sqrt_nonneg N) :
    (1:ℝ) ≤ 1+√N)]) h

theorem delay_small (R r N : ℝ) (hr : 0 < r) (hn : 1 ≤ N) (he : r*√N = R)
    (hh : r ≤ R^3) : delay N ≤ 4*r := by
  have hp := zero_lt_one.trans_le hn
  have hw := one_le_sqrt.mpr hn
  have hu : 1 ≤ r^2*N*√N := by
    apply le_of_mul_le_mul_left _ hr
    rw [← he] at hh
    rw [mul_pow,pow_succ (√N),sq_sqrt hp.le] at hh
    linarith
  have hv : √(1+√N) ≤ 2*(r*N) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have h := mul_le_mul_of_nonneg_right hu (sqrt_nonneg N)
    rw [mul_assoc (r^2*N),← sq,sq_sqrt hp.le] at h
    nlinarith
  have hq : 0 < 1+√N := by positivity
  have hl := log_le_sub_one_of_pos (sqrt_pos.mpr hq)
  rw [log_sqrt hq.le] at hl
  rw [delay,div_le_iff₀ hp]
  linarith

theorem loss_pos (S : Zoom l R r h) : ∀ᶠ i in l, 0 < loss R r i :=
  S.np.mono fun _ hi => delay_pos hi

theorem loss_order (S : Zoom l R r h) : loss R r =O[l] r := by
  apply IsBigO.by_le (C := 4) (by norm_num)
  filter_upwards [S.rp,S.long.eventually (eventually_ge_atTop 1),S.scale,S.radius,loss_pos S]
    with i hr hn he hh hp
  rw [abs_of_pos hp]
  exact delay_small _ _ _ hr hn he hh.2

theorem loss_lower (S : Zoom l R r h) :
    ∀ᶠ i in l, r i^2 ≤ R i^2*loss R r i := by
  filter_upwards [S.rp,S.np] with i hr hn
  have hh := log_nonneg (le_add_of_nonneg_right (sqrt_nonneg (count R r i)) :
    (1:ℝ) ≤ 1+√(count R r i))
  rw [loss,delay,← mul_div_assoc,le_div_iff₀ hn]
  have he : r i^2*count R r i = R i^2 := by unfold count span; field_simp
  rw [he]
  exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)

theorem loss_upper (S : Zoom l R r h) :
    ∀ᶠ i in l, R i^2*loss R r i ≤ 2*r i^2*|log (r i^2)| := by
  have hv : Tendsto (fun i => log (r i^2)) l atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using S.vanishes.pow 2,S.rp.mono fun _ hi => sq_pos_of_pos hi⟩)
  filter_upwards [S.rp,S.np,S.radius,S.scale,S.vanishes.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1/3)),hv.eventually (eventually_le_atBot (-1))]
    with i hr hn hh he hsmall hlog
  have hu : 1+√(count R r i) ≤ (r i^2)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (he.trans_le hh.1.2) hr.le]
  have hl := log_le_log (by positivity) hu
  rw [log_inv] at hl
  rw [loss,delay,← mul_div_assoc,div_le_iff₀ hn,abs_of_neg (by linarith : log (r i^2) < 0)]
  have hh' : r i^2*count R r i = R i^2 := by unfold count span; field_simp
  rw [← hh']
  nlinarith only [mul_le_mul_of_nonneg_left (show 1+log (1+√(count R r i)) ≤ -2*log (r i^2)
    by linarith) (mul_nonneg (sq_nonneg (r i)) hn.le)]

theorem fall_envelope (S : Zoom l R r h) (hj : j.rising = false) :
    Envelope l (slow j R r) (fun i => R i*loss R r i) := by
  refine ⟨S.np.mono fun _ hi => slow_cont j _ hi,?_,IsBigO.by_le (C := 2) two_pos.le ?_⟩
  · filter_upwards [S.pos,S.np] with i hr hn
    exact fun _ ht => div_nonneg (by positivity) (divisor_pos j hn ht).le
  filter_upwards [S.pos,S.np] with i hr hn
  have he := log_nonneg (le_add_of_nonneg_right (sqrt_nonneg (count R r i)) :
    (1:ℝ) ≤ 1+√(count R r i))
  rw [slow,slow_down hj _ hn,abs_of_nonneg (by positivity),loss,delay]
  field_simp
  linarith
end KineticCanards.Circuit
