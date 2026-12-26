module
public import Solution.MomentScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Products, sums and images of observables at every fixed moment order. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open scoped ENNReal
variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable {μ : ProbabilityMeasure E} {ν : ι → ProbabilityMeasure E} {f g : E → ℝ} {B : ℝ}

variable {Y : ι → ProbabilityMeasure E} {X Z : ι → E → ℝ} {d e a w : ι → ℝ}


namespace Scale
variable (H : Scale l Y X w)
include H

theorem mul (G : Scale l Y Z e) :
    Scale l Y (fun i p => X i p*Z i p) (fun i => w i*e i) := by
  refine ⟨H.full,(H.regular.and G.regular).mono fun _ hi => hi.1.mul hi.2,fun n => ?_⟩
  apply order_of_square
  have hh := (H.order (n*2)).mul (G.order (n*2))
  simp only [abs_mul,mul_pow]
  have hv := hh
  simp only [pow_mul] at hv
  refine IsBigO.trans (IsBigO.by_pos ?_) hv
  filter_upwards [H.full,H.regular,G.regular] with i hf hu hv
  refine ⟨sq_nonneg _,?_⟩
  simpa only [pow_mul] using hf.cauchy (hu.abs.pow n) (hv.abs.pow n)

theorem times (G : Scale l Y Z (fun _ => 1)) :
    Scale l Y (fun i p => X i p*Z i p) w := by simpa using H.mul G

omit [BorelSpace E] in
theorem pow (n : ℕ) : Scale l Y (fun i p => X i p^n) (fun i => w i^n) := by
  refine ⟨H.full,H.regular.mono fun _ hi => hi.pow n,fun m => ?_⟩
  simpa only [abs_pow,pow_mul] using H.order (n*m)

theorem add (G : Scale l Y Z w) : Scale l Y (fun i p => X i p+Z i p) w := by
  refine ⟨H.full,(H.regular.and G.regular).mono fun _ hi => hi.1.add hi.2,fun n => ?_⟩
  have hh := ((H.order n).add (G.order n)).const_mul_left ((2:ℝ)^(n-1))
  refine IsBigO.trans (IsBigO.by_pos ?_) hh
  filter_upwards [H.full,H.regular,G.regular] with i hf hu hv
  refine ⟨mean_rpow_nonneg ..,?_⟩
  rw [← hf.add (hu.abs.pow n) (hv.abs.pow n),← mean_mul]
  apply hf.mono ((hu.add hv).abs.pow n) ((Moderate.const _).mul
    ((hu.abs.pow n).add (hv.abs.pow n)))
  intro p
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le ..) _).trans
    (add_pow_le (abs_nonneg _) (abs_nonneg _) _)

theorem sub (G : Scale l Y Z w) : Scale l Y (fun i p => X i p-Z i p) w := by
  simpa only [sub_eq_add_neg] using H.add G.neg

theorem mul_const (c : ℝ) : Scale l Y (fun i p => X i p*c) w :=
  H.times (scalar H.full (isBigO_const_one _ _ _))

theorem const_mul (c : ℝ) : Scale l Y (fun i p => c*X i p) w := by
  simpa only [mul_comm c] using H.mul_const c

theorem left (hd : d =O[l] e) : Scale l Y (fun i p => d i*X i p) (fun i => e i*w i) :=
  (scalar H.full hd).mul H

omit [BorelSpace E] in
theorem sq : (fun i => mean (Y i) (fun p => X i p^2)) =O[l] fun i => w i^2 := by
  simpa only [sq_abs] using H.order 2

end Scale

theorem Scale.of_even (hf : ∀ᶠ i in l, Full (Y i)) (hg : ∀ᶠ i in l, Moderate (X i))
    (h : ∀ n : ℕ, (fun i => mean (Y i) (fun p => X i p^(2*(n+1)))) =O[l]
      fun i => w i^(2*(n+1))) : Scale l Y X w := by
  refine ⟨hf,hg,fun n => ?_⟩
  cases n with
  | zero => simp only [pow_zero,mean_const]; exact isBigO_refl _ _
  | succ n =>
    apply order_of_square
    have he := h n
    rw [Nat.mul_comm 2] at he
    simp only [pow_mul] at he
    refine IsBigO.trans (IsBigO.by_pos ?_) he
    filter_upwards [hf,hg] with i hi hh
    exact ⟨sq_nonneg _,by simpa only [← abs_pow, abs_sq] using hi.square (hh.abs.pow (n+1))⟩

end KineticCanards.Response
