module
public import Solution.PeakBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A complete set of conclusions at one history and one scale. -/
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

variable {X Y : ι → Tape}

variable {U V : ι → Peaks} {J I : ι → Drive}

namespace Fit
variable {B C M : ℝ}

structure Report (P : Physical K b Rm) (ρ r R C : ℝ) (U : Peaks) : Prop where
  valid : (U.current P ρ r).Valid
  before : (U.drop 1).topLaw P ρ r = (U.current P ρ r).μ dR 0
  terrain : (U.current P ρ r).Terrain (U.top 0) (U.depth P ρ r)
  drift : U.drift P ρ r ∈ Icc (Branch.center b/2) (2*Branch.center b)
  error : |U.miss P ρ r| ≤ C*r^2*|log (r^2)|/R
  small : |U.miss P ρ r| ≤ C*(R*r)
  residual : |U.residual P ρ r| ≤ C*(R*r)
  near : ∀ j, ∀ s ∈ seg, W₂ ((U.current P ρ r).μ j s)
    (referenceLaw P.strong U.σ (Tilt.fold K (U.σ^2))) ≤ C*R
  rise : ∀ j : Stage, j.rising = true → ∀ s ∈ seg, W₂ ((U.current P ρ r).μ j s)
    (referenceLaw P.strong U.σ (x ((U.current P ρ r).μ j s))) ≤ C*(U.σ*r)

theorem AtScale.report (H : AtScale l P A L ρ R r h U) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in l, Report P ρ (r i) (R i) C (U i) := by
  have hn : ∀ᶠ i in l, 0 ≤ R i*r i :=
    (H.zoom.nonneg.and H.zoom.rnn).mono fun _ h => mul_nonneg h.1 h.2
  filter_upwards [H.error,majorant H.self.small.fst hn,majorant H.self.residual.fst hn,
    H.near,H.rise (j := uL) rfl,H.rise (j := uR) rfl] with C he hs hv hn' hl hr
  filter_upwards [he,hs,hv,hn',hl,hr,H.consistent.laps,H.before,H.admissible.terrain,
    H.drift_range] with i hi hj hk hh h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨h₃ 0,h₄,h₅ 0,h₆,hi,hj,hk,hh,?_⟩
  intro j ha
  cases j
  · contradiction
  · contradiction
  · exact h₁
  exact h₂

namespace Report
variable {U : Peaks} {r R : ℝ} (H : Report P ρ r R C U)
include H

theorem top : x (U.topLaw P ρ r) = U.top 0+Tilt.fold K (U.σ^2) :=
  sub_eq_iff_eq_add.mp H.terrain.top

theorem reach : Reaches K b (Tilt.offset K b (U.σ^2) - r^2*U.drift P ρ r)
    (r^2) (U.σ^2) ((U.drop 1).topLaw P ρ r) (U.topLaw P ρ r) := by
  rw [H.before]
  exact H.valid.reach

theorem closed (he : U.drop 1 = U) : (U.current P ρ r).Closed := by
  have hh := H.before
  rw [he] at hh
  exact ⟨H.valid,hh⟩

end Report
end Fit
end KineticCanards.Circuit
