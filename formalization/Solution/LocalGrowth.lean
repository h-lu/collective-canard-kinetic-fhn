module
public import Solution.VarianceParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Polynomial growth in the centered voltage, locally uniform in the two frozen parameters. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

scoped notation "Base" => (ℝ × ℝ)
scoped notation "Point" => ((ℝ × ℝ) × ℝ)
scoped notation "TestFn" => (((ℝ × ℝ) × ℝ) → ℝ)

def Growth (F : TestFn) : Prop :=
  ∀ s : Set Base, IsCompact s → ∃ n : ℕ, ∃ C > 0, ∀ p ∈ s, ∀ u,
    |F (p,u)| ≤ C*(1+|u|)^n

def δ (v : Point) (F : TestFn) (y : Point) := fderiv ℝ F y v

def Level : ℕ → TestFn → Prop
  | 0, F => Growth F
  | n+1, F => Growth F ∧ ∀ v, Level n (δ v F)

structure Regular (F : TestFn) : Prop where
  smooth : ContDiff ℝ ∞ F
  control : ∀ n, Level n F

def param (f : Base → ℝ) (y : Point) := f y.1
def coord (y : Point) := y.2

variable {F G : TestFn} {n : ℕ}

theorem Level.growth (h : Level n F) : Growth F := by
  cases n with
  | zero => exact h
  | succ n => exact (show Growth F ∧ _ from h).1

theorem Level.dir (h : Level (n+1) F) (v : Point) : Level n (δ v F) :=
  (show Growth F ∧ ∀ v, Level n (δ v F) from h).2 v

theorem Regular.growth (h : Regular F) : Growth F := h.control 0
theorem Regular.dir (h : Regular F) (v : Point) : Regular (δ v F) :=
  ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_const,
    fun n => (h.control (n+1)).dir v⟩

theorem Growth.add (h : Growth F) (g : Growth G) : Growth (fun p => F p + G p) := by
  intro s hs
  obtain ⟨n,C,hC,h₁⟩ := h s hs
  obtain ⟨m,D,hD,h₂⟩ := g s hs
  refine ⟨n+m,C+D,add_pos hC hD,fun p hp u => ?_⟩
  rw [add_mul]
  have hh : 1 ≤ 1+|u| := le_add_of_nonneg_right (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add
    ((h₁ p hp u).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hh (Nat.le_add_right _ _)) hC.le))
    ((h₂ p hp u).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hh (Nat.le_add_left _ _)) hD.le)))

theorem Growth.mul (h : Growth F) (g : Growth G) : Growth (fun p => F p * G p) := by
  intro s hs
  obtain ⟨n,C,hC,h₁⟩ := h s hs
  obtain ⟨m,D,hD,h₂⟩ := g s hs
  refine ⟨n+m,C*D,mul_pos hC hD,fun p hp u => ?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (h₁ _ hp _) (h₂ _ hp _) (abs_nonneg _) (by positivity)

theorem Growth.param {f : Base → ℝ} (hf : Continuous f) : Growth (param f) := by
  intro s hs
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨0,|C|+1,by positivity,fun p hp u => ?_⟩
  rw [pow_zero,mul_one]
  exact (hC p hp).trans (by linarith [le_abs_self C])

theorem growth_coord : Growth coord := by
  intro s _
  exact ⟨1,1,one_pos,fun p _ u => by simp [coord]⟩

end KineticCanards.Poisson
