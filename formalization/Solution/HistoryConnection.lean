module
public import Solution.PeakHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Continuity and exact forward evolution for the history chart, with fixed cell parameter. -/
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
variable {R r h d e : ℝ} {j : Stage} {n : ℕ} {J I : Drive}

namespace Fit
variable {B C M S N c a ε D E σ : ℝ} {U V : Peaks}

namespace LocalData
variable (H : LocalData P ρ B h r R C σ d)
include H

theorem bounded :
    ∃ M, ∀ y, History.Box d y → |histDrift P ρ r R σ y - histDrift P ρ r R σ 0| ≤ M := by
  refine ⟨C*d/σ^2,fun y hy => ?_⟩
  change |(history σ R y).drift P ρ r/σ^2-(history σ R 0).drift P ρ r/σ^2| ≤ _
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg σ)]
  exact div_le_div_of_nonneg_right (H.changes hy H.center hy.near_zero).drift (sq_nonneg _)

theorem continuous : History.AtZero d (histLaw P ρ r R σ) := by
  intro δ hδ
  have hp := H.pos
  refine ⟨δ/2/C,by positivity,fun y hy hy' => ?_⟩
  have hv := (H.changes hy H.center hy'.near_zero).nearby.laws uR 1 (by simp)
  rw [mul_div_cancel₀ _ hp.ne'] at hv
  exact hv.trans_lt (half_lt_self hδ)

theorem larger (y : History.Seq) (hy : History.Box d y) (hp : 0 < y 0) :
    x (histLaw P ρ r R σ 0) < x (histLaw P ρ r R σ y) := by
  rw [histLaw,histLaw,(H.report H.center).top,(H.report hy).top]
  simp only [history,History.radius,Pi.zero_apply,mul_zero,add_zero]
  exact add_lt_add_left (lt_add_of_pos_right _ (mul_pos H.radius.1 hp)) _

theorem reach (y : History.Seq) (hy : History.Box d y)
    (he : histDrift P ρ r R σ y = histDrift P ρ r R σ 0) :
    Reaches K b (Tilt.offset K b (σ^2)-r^2*(repeatPeak σ R).drift P ρ r)
      (r^2) (σ^2) (histLaw P ρ r R σ (History.drop 1 y)) (histLaw P ρ r R σ y) := by
  have hd : (history σ R y).drift P ρ r = (history σ R 0).drift P ρ r :=
    (div_left_inj₀ (sq_pos_of_pos H.noise).ne').mp he
  rw [history_zero] at hd
  rw [histLaw,history_drop,← hd]
  exact (H.report hy).reach

theorem fit (w : ℝ) :
    (repeatPeak σ (History.radius R w)).drift P ρ r =
      σ^2 * histDrift P ρ r R σ (History.constant w) :=
  (mul_div_cancel₀ _ (sq_pos_of_pos H.noise).ne').symm

theorem variance (hN : 2*C ≤ N) :
    History.Osc d (History.defect (histTemp P ρ r R σ)
      (fun y => P.memory σ R (y 1)) (fun y => P.fit σ R (P.χ σ) (y 1))) (N*r) := by
  intro x y e hx hy hn
  rw [defect_eq,defect_eq]
  refine (H.changes hx hy hn).residual.trans ?_
  have ht : C*R ≤ N := (mul_le_mul_of_nonneg_left (H.radius.2.trans P.radius.2).le H.pos.le).trans
    (by simpa only [mul_comm C] using hN)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht H.rate.le) hn.nonneg

theorem matching (hN : C ≤ N) :
    History.Osc d (History.discrepancy (histDrift P ρ r R σ) (histTemp P ρ r R σ)) (N*r) := by
  intro x y e hx hy hn
  rw [mismatch_eq]
  refine (H.batch.sharp _ _ e (H.usable hx) (H.usable hy) (history_gap H.radius.1 hn) rfl).trans ?_
  rw [mul_assoc N]
  exact mul_le_mul_of_nonneg_right hN (mul_nonneg H.rate.le hn.nonneg)

theorem origin (he : P.memory σ R 0 ≤ 1-c*R) (hc : C ≤ c*N) (hn : 0 < N) :
    |History.defect (histTemp P ρ r R σ) (fun y => P.memory σ R (y 1))
      (fun y => P.fit σ R (P.χ σ) (y 1)) 0| ≤ (1-P.memory σ R 0)*(N*r) := by
  rw [defect_eq]
  refine (H.report H.center).residual.trans ?_
  calc
    C*(R*r) ≤ c*N*(R*r) := mul_le_mul_of_nonneg_right hc (mul_nonneg H.radius.1.le H.rate.le)
    _ = c*R*(N*r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [he]) (mul_pos hn H.rate).le

end LocalData
end Fit
end KineticCanards.Circuit
