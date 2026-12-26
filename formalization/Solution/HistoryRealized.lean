module
public import Solution.HistoryConnection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Realization of all inverse-chart hypotheses from the fitted excursions. -/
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

theorem estimates_mono (he : P.Estimates σ R (P.χ σ) c M) (hM : M ≤ N) :
    P.Estimates σ R (P.χ σ) c N := by
  refine ⟨⟨he.slope.1,he.slope.2.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))⟩,
    he.memory,?_⟩
  intro x y e hx hy hn
  exact (he.lip hx hy hn).trans (mul_le_mul_of_nonneg_right hM hn.nonneg)

theorem LocalData.input (H : LocalData P ρ B h r R C σ d)
    (he : P.Estimates σ R (P.χ σ) c N) (hn : 0 < N)
    (hN : 2*C ≤ N) (hc : C ≤ c*N) :
    Nonempty (History.Input K b (Tilt.offset K b (σ^2)-r^2*(repeatPeak σ R).drift P ρ r)
      (r^2) (σ^2) R c N (fun S => (repeatPeak σ S).drift P ρ r)
      ((repeatPeak σ R).topLaw P ρ r)) := by
  have hr := H.rate
  refine ⟨⟨d,H.size.1,histDrift P ρ r R σ,histTemp P ρ r R σ,
    P.fit σ R (P.χ σ),P.memory σ R,histLaw P ρ r R σ,
    P.χ σ*P.gain (σ,R)*R^2,he.slope,P.fit_deriv _ _ _,he.memory,P.memory_smooth _ _,
    he.lip.restrict H.size.2,H.bounded,?_,?_,?_,?_,H.continuous,H.larger,H.reach,fun w _ => H.fit w⟩⟩
  · rw [sqrt_sq hr.le]
    exact H.origin he.memory.2 hc hn
  · rw [sqrt_sq hr.le]
    exact H.variance hN
  · rw [sqrt_sq hr.le]
    exact H.matching (by linarith only [hN,H.pos])
  rw [histLaw,history_zero]

theorem Batch.input (H : Batch P ρ B h r R C)
    (hb : Usable Rm B h r R (repeatPeak σ R)) (hR : R ∈ Ioo 0 Rm)
    (hC : 0 < C) (hr : 0 < r) (he : P.Estimates σ R (P.χ σ) c N)
    (hn : 0 < N) (hN : 2*C ≤ N) (hc : C ≤ c*N) :
    Nonempty (History.Input K b (Tilt.offset K b (σ^2)-r^2*(repeatPeak σ R).drift P ρ r)
      (r^2) (σ^2) R c N (fun S => (repeatPeak σ S).drift P ρ r)
      ((repeatPeak σ R).topLaw P ρ r)) := by
  obtain ⟨d,hd,hw⟩ := relative_room hR
  have hi : LocalData P ρ B h r R C σ d := ⟨H,hb,hR,hd,hw,hC,hr⟩
  exact hi.input he hn hN hc

end Fit
end KineticCanards.Circuit
