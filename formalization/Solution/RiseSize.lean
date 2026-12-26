module
public import Solution.RiseExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two-sided estimates that retain the exact square-root scale at the turn. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L R κ : ℝ}

namespace Rise
variable {Y Z : ℝ → ℝ} (P : Rise L R N κ)

def shape (N t : ℝ) := min 1 (N*t)
def size (N t : ℝ) := √(shape N t)

theorem X_nonneg (ht : t ∈ seg) : 0 ≤ P.X t :=
  le_trans (div_nonneg (mul_nonneg P.scales.np.le (sub_nonneg.mpr ht.2)) P.scales.lp.le)
    (P.x t ht).1

theorem X_bound (ht : t ∈ seg) : P.X t ≤ L*N :=
  (P.x t ht).2.trans (mul_le_of_le_one_right
    (mul_nonneg P.scales.lp.le P.scales.np.le) (by linarith [ht.1]))

theorem speed_range (h : P.Solution Y) (ht : t ∈ seg) : speed Y t ∈ Icc 0 (3*L) :=
  ⟨sqrt_nonneg _,sqrt_le_iff.mpr ⟨by linarith [P.scales.lp],
    (P.upper h ht).trans (P.wall_size ht).2⟩⟩

theorem initial_upper (h : P.Solution Y) (ht : t ∈ seg) : Y t ≤ 9*L^2*N*t := by
  apply compare h.cont (G := fun t => 9*L^2*N*t) (by fun_prop) (by simp [h.zero]) _ ht
  intro z hz _
  have hz' := Ioo_subset_Icc_self hz
  refine ⟨_,_,h.deriv _ hz',hasDerivAt_const_mul _,?_⟩
  rw [P.lin]
  have hv := P.speed_range h hz'
  have hf := (le_abs_self _).trans ((P.forcing _ hz' _ hv).trans (P.scales.atten hz'))
  have hx := mul_le_mul_of_nonneg_left (show P.B z-speed Y z ≤ L by
    linarith [(P.target z hz').2,hv.1]) (P.X_nonneg hz')
  change P.rhs z (speed Y z) ≤ _
  unfold rhs
  have hn := P.scales.np
  linarith [mul_le_mul_of_nonneg_right (P.X_bound hz') P.scales.lp.le,
    mul_le_mul_of_nonneg_right P.scales.mg_le hn.le,
    mul_le_mul_of_nonneg_right (show 1 ≤ L^2 by nlinarith [P.scales.large]) hn.le]

theorem square_bounds (h : P.Solution Y) (ht : t ∈ seg) :
    Y t ∈ Icc (margin L*shape N t) (9*L^2*shape N t) := by
  have hh := P.trial_of_solution h
  have hn := P.scales.np
  rcases le_total t (1/N) with he|he
  · have h₁ : N*t ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hn).mp he
    rw [shape,min_eq_right h₁,← mul_assoc,← mul_assoc]
    exact ⟨le_trans (by linarith [mul_nonneg P.scales.mass.le ht.1])
      (show 4*margin L*N*t ≤ Y t from P.first_bound hh ⟨ht.1,he⟩),P.initial_upper h ht⟩
  · have h₁ : 1 ≤ N*t := by rw [mul_comm]; exact (div_le_iff₀ hn).mp he
    rw [shape,min_eq_left h₁,mul_one,mul_one]
    have hl := P.later_bound hh ⟨he,ht.2⟩
    have hg : allowance L R N t ≤ margin L := (P.scales.kernel_range ht).2
    unfold lower at hl
    exact ⟨by linarith [P.scales.mg],by linarith [P.upper h ht,(P.wall_size ht).2]⟩

theorem speed_bounds (h : P.Solution Y) (ht : t ∈ seg) :
    speed Y t ∈ Icc (1/(8*L)*size N t) (3*L*size N t) := by
  have hl := P.scales.lp
  obtain ⟨he,hf⟩ := P.square_bounds h ht
  have ha := sqrt_le_sqrt he
  have hb := sqrt_le_sqrt hf
  rw [margin,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)] at ha
  rw [show 9*L^2 = (3*L)^2 by ring,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)] at hb
  exact ⟨ha,hb⟩

theorem late_speed (h : P.Solution Y) (ht : t ∈ Icc (1/N) 1) :
    1/(8*L) ≤ speed Y t := by
  have hh := P.scales.np
  have he : 1 ≤ N*t := by rw [mul_comm]; exact (div_le_iff₀ hh).mp ht.1
  have hv := (P.speed_bounds h (show t ∈ seg from ⟨(by positivity : 0 ≤ 1/N).trans ht.1,ht.2⟩)).1
  simpa only [size,shape,min_eq_left he,sqrt_one,mul_one] using hv

end Rise
end KineticCanards.Speed
