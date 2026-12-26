module
public import Solution.CloudLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Polynomial moments of both coordinates, and of a synchronized pair, uniformly in the mesh. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}


theorem real_moment (x : ℝ) (n : ℕ) : |x|^n ≤ (n.factorial:ℝ)*2*cosh x := by
  have h := pow_div_factorial_le_exp _ (abs_nonneg x) n
  have hh : exp |x| ≤ 2*cosh x := by
    rw [← cosh_abs,cosh_eq]
    linarith [exp_pos (-|x|)]
  exact ((div_le_iff₀ (by positivity : (0:ℝ) < n.factorial)).mp
    (h.trans hh)).trans_eq (by ring)

theorem norm_point (p : Plane) : ‖p‖ ≤ |p 0|+|p 1| := by
  have h := EuclideanSpace.norm_sq_eq p
  simp only [Fin.sum_univ_two,Real.norm_eq_abs] at h
  nlinarith [norm_nonneg p,abs_nonneg (p 0),abs_nonneg (p 1),
    mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]

theorem le_growth (p : Plane) (i : Fin 2) : |p i| ≤ growth p := by
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact PiLp.norm_apply_le p i

namespace Safe
variable {X : Cloud Plane} (H : Safe r X)
include H

theorem costU (n : ℕ) :
    X.avg (fun p => |p 0|^n) ≤ (n.factorial:ℝ)*2*budget := by
  refine (X.mono (fun p => real_moment (p 0) n)).trans ?_
  rw [Cloud.mul]
  exact mul_le_mul_of_nonneg_left H.U (by positivity)

theorem costV (n : ℕ) (hr : 0 ≤ r) :
    X.avg (fun p => |p 1|^n) ≤ (4/vscale r)^n*((n.factorial:ℝ)*2*budget) := by
  have hp := vscale_pos hr
  have aux (p : Plane) : |p 1|^n ≤ (4/vscale r)^n*((n.factorial:ℝ)*2*vCost r p) := by
    have he : |p 1| = 4/vscale r*|vscale r*p 1/4| := by
      rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<4)]
      field_simp
    rw [he,mul_pow]
    exact mul_le_mul_of_nonneg_left (real_moment _ n) (by positivity)
  refine (X.mono aux).trans ?_
  rw [Cloud.mul,Cloud.mul]
  gcongr
  exact H.V

omit H in
theorem control {Y : ι → Cloud Plane} (hr : 0 ≤ r) (h : ∀ᶠ i in l, Safe r (Y i)) :
    Controlled l Y := by
  intro n
  have hp := vscale_pos hr
  have hb : 0 ≤ budget := by linarith [budget_lower]
  let B := (n.factorial:ℝ)*2*budget
  let A := (2:ℝ)^(n-1)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A*(1+A*(B+(4/vscale r)^n*B)),by unfold B; positivity,?_⟩
  have aux (p : Plane) : growth p^n ≤ A*(1+A*(|p 0|^n+|p 1|^n)) := by
    have h₁ := add_pow_le zero_le_one (norm_nonneg p) n
    rw [one_pow] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((pow_le_pow_left₀ (norm_nonneg p) (norm_point p) n).trans
        (add_pow_le (abs_nonneg _) (abs_nonneg _) n))) ha)
  filter_upwards [h] with i hi
  refine ((Y i).mono aux).trans ?_
  rw [Cloud.mul,Cloud.add,Cloud.const,Cloud.mul,Cloud.add]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (hi.costU n) (hi.costV n hr)) ha)) ha

end Safe

theorem Controlled.pair [NormedAddCommGroup E] [NormedAddCommGroup F] {X : ι → Cloud (E × F)}
    (hx : Controlled l (fun i => (X i).push Prod.fst))
    (hy : Controlled l (fun i => (X i).push Prod.snd)) : Controlled l X := by
  intro n
  obtain ⟨A,ha,hA⟩ := hx n
  obtain ⟨B,hb,hB⟩ := hy n
  have he (p : E × F) : growth p^n ≤ growth p.1^n+growth p.2^n := by
    have h₁ := pow_nonneg (growth_pos p.1).le n
    have h₂ := pow_nonneg (growth_pos p.2).le n
    unfold growth
    rw [Prod.norm_def]
    cases le_total ‖p.1‖ ‖p.2‖ with
    | inl h => rw [max_eq_right h]; exact le_add_of_nonneg_left h₁
    | inr h => rw [max_eq_left h]; exact le_add_of_nonneg_right h₂
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hA,hB] with i hi hj
  rw [Cloud.avg_push] at hi hj
  exact ((X i).mono he).trans (((X i).add _ _).trans_le (add_le_add hi hj))

end KineticCanards.Response
