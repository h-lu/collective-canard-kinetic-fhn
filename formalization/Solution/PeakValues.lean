module
public import Solution.LapContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Peak observables of the most recent fitted excursion, including the previous crossing. -/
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

namespace Peaks
variable (U : Peaks) (P : Physical K b Rm) (ρ r : ℝ)

def drift := (U.run P ρ r).fit P ρ r 0
def depth := landing P U.σ (U.top 1) (((U.run P ρ r).block 0).pick P ρ r).1
def miss := U.depth P ρ r - Tilt.landing K (U.σ^2) (U.top 1)
def moment := Mixed ((U.run P ρ r).track P ρ r (idx uR 0) 0)
  Response.U (fun z => Response.V z^2) (fun _ => 1)
def temperature := P.χ U.σ * U.moment P ρ r
def residual :=
  U.temperature P ρ r - P.q (U.σ,U.top 1)*(U.drop 1).temperature P ρ r -
    (1-P.q (U.σ,U.top 1))*(P.χ U.σ*P.τ (U.σ,U.top 1))
def normalized := U.drift P ρ r/U.σ^2
def remainder := U.normalized P ρ r - U.temperature P ρ r

end Peaks

theorem newest (l : Filter ι) : Tendsto (fun i => (i,0)) l (rows l) :=
  across_map tendsto_id (Eventually.of_forall fun _ => trivial)

theorem equal_height (P : Physical K b Rm) :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Ioc (0:ℝ) Rm, landing P σ z 0 = Tilt.landing K (σ^2) z := by
  have hd : Tendsto (fun σ : ℝ => σ^2) (𝓝 0) (𝓝 0) := by simpa using (tendsto_id (x := 𝓝 (0:ℝ))).pow 2
  have ht : dilation 0 = 1 := by
    nlinarith [dilation_pos 0,dilation_eq (t := 0) (by norm_num)]
  filter_upwards [P.landing,hd.eventually (Tilt.shape_region P.strong P.radius)] with σ hs hg
  intro z hz
  rw [landing,ht,mul_one,← hs z hz hg,P.inv_apply,neg_neg]

namespace Given
variable (H : Given l P A L ρ R r h U)
include H

theorem miss_eq :
    ∀ᶠ i in l, bottom P ρ r (run P ρ r U) (i,0)-ideal P (run P ρ r U) (i,0) =
      (U i).miss P ρ (r i) := by
  filter_upwards [H.admissible.sigma_limit.eventually (equal_height P),H.data] with i he hi
  change (U i).depth P ρ (r i) - landing P (run P ρ r U i).σ ((U i).top 1) 0 = _
  rw [he _ (hi.peaks 1).1]
  rfl

theorem moment_previous :
    ∀ᶠ i in l, ((U i).drop 1).moment P ρ (r i) = crossing P ρ r (run P ρ r U) (i,1) := by
  filter_upwards [H.drop_track fun _ => 1] with i hi
  rw [Peaks.moment,hi _ _ (by simp)]
  rfl

theorem residual_eq :
    ∀ᶠ i in l, P.χ (U i).σ * discrepancy P ρ r (run P ρ r U) (i,0) =
      (U i).residual P ρ (r i) := by
  filter_upwards [H.moment_previous] with i hi
  have he : crossing P ρ r (run P ρ r U) (i,0) = (U i).moment P ρ (r i) := rfl
  have hq : peakPoint (run P ρ r U) (i,0) = ((U i).σ,(U i).top 1) := rfl
  rw [discrepancy,hq,he,Peaks.residual,Peaks.temperature,Peaks.temperature,hi]
  rw [show ((U i).drop 1).σ = (U i).σ from rfl,show prior (i,0) = (i,1) from rfl]
  ring

theorem drift_range : ∀ᶠ i in l, (U i).drift P ρ (r i) ∈
    Icc (Branch.center b/2) (2*Branch.center b) :=
  (newest l).eventually H.admissible.solved.valid.bias

end Given
end KineticCanards.Circuit
