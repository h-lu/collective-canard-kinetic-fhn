module
public import Solution.TroughEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Integrating the discrepancy from the reduced speed in a turn layer. -/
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


def opposite : Stage → Stage
  | uR => dL
  | _ => dR

theorem opposite_root (hj : j.rising = true) : (opposite j).root = j.root := by
  cases j <;> first | rfl | contradiction

theorem opposite_down (j : Stage) : (opposite j).rising = false := by cases j <;> rfl

theorem boundary_cost {κ N : ℝ} (hk : 0 < κ) (hn : 0 < N) (_hs : 0 ≤ s) :
    max (1/√N) s * (√N+N*s) ≤ 2*(1+κ⁻¹)*(1+κ*N*s^2)^2 := by
  have he := sq_sqrt hn.le
  have hf := sq_nonneg (√N*s-1)
  have hg : √N*s ≤ 1+N*s^2 := by
    nlinarith [congrArg (· * s^2) he,sq_nonneg (√N*s)]
  have ht : max (1/√N) s*(√N+N*s) ≤ 2*(1+N*s^2) := by
    rcases le_total s (1/√N) with h|h
    · rw [max_eq_left h,mul_add,one_div_mul_cancel (sqrt_pos.mpr hn).ne',
        show 1/√N*(N*s) = √N*s by field_simp; nlinarith [congrArg (· * s) he]]
      linarith [mul_nonneg hn.le (sq_nonneg s)]
    rw [max_eq_right h]
    linarith
  have hu : 1+N*s^2 ≤ (1+κ⁻¹)*(1+κ*N*s^2) := by
    have h₀ : κ⁻¹*(κ*N*s^2) = N*s^2 := by field_simp
    rw [add_mul,one_mul,mul_add,h₀]
    linarith [inv_pos.mpr hk,mul_nonneg (mul_pos hk hn).le (sq_nonneg s)]
  have hv : 1 ≤ 1+κ*N*s^2 := le_add_of_nonneg_right (by positivity)
  exact ht.trans ((mul_le_mul_of_nonneg_left hu two_pos.le).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)))

theorem layer_cost {κ N R : ℝ} (hk : 0 < κ) (hn : 0 < N) (hp : 0 < R)
    (hj : j.rising = true) (hs : s ∈ seg) :
    slowPace j R N s*layer κ N (j.coord s) ≤
      2*(1+κ⁻¹)*slowPace (opposite j) R N s := by
  have hr := (j.root_mem hs).1
  have he := boundary_cost hk hn hr
  rw [slowPace,slowPace,divisor,divisor,ite_eq_left hj,opposite_down,
    ite_eq_right (by simp),opposite_root hj,div_div_eq_mul_div,div_one,layer,Stage.coord]
  have hu : 0 < 1+κ*N*j.root s^2 := by positivity
  have hv : 0 < √N+N*j.root s := by positivity
  field_simp at he ⊢
  linarith

def wall (j : Stage) (R r : ι → ℝ) (i : ι) (s : ℝ) :=
  slow (opposite j) R r i s+R i*r i

theorem wall_envelope (S : Zoom l R r h) (j : Stage) :
    Envelope l (wall j R r) (fun i => R i*r i) := by
  have ht := fall_envelope S (opposite_down j)
  have hs : Envelope l (slow (opposite j) R r) (fun i => R i*r i) :=
    ⟨ht.cont,ht.nn,ht.size.trans ((isBigO_refl ..).mul (loss_order S))⟩
  refine hs.add (N := fun i _ => R i*r i) ⟨Eventually.of_forall fun _ => continuousOn_const,
    (S.pos.and S.rp).mono fun _ h _ _ => (mul_pos h.1 h.2).le,?_⟩
  simp only [total.const]
  exact isBigO_refl ..
end KineticCanards.Circuit
