module
public import Solution.PeakValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform paired estimates for the landing, the fitted drift and the variance defect. -/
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

structure AtScale (l : Filter ι) (P : Physical K b Rm) (A L ρ : ℝ) (R r h : ι → ℝ)
    (U : ι → Peaks) : Prop extends Given l P A L ρ R r h U where
  positive : ∀ᶠ i in l, 0 < (U i).σ
  scale : r =O[l] fun i => (U i).σ

structure Paired (l : Filter ι) (P : Physical K b Rm) (A L ρ : ℝ) (R r h d : ι → ℝ)
    (U V : ι → Peaks) : Prop where
  left : AtScale l P A L ρ R r h U
  right : AtScale l P A L ρ R r h V
  gap : ∀ᶠ i in l, Gap (R i) (d i) (U i) (V i)

theorem AtScale.self (H : AtScale l P A L ρ R r h U) :
    Paired l P A L ρ R r h (fun _ => 0) U U :=
  ⟨H,H,H.zoom.nonneg.mono fun _ hi => Gap.refl _ hi le_rfl⟩

namespace Paired
variable (H : Paired l P A L ρ R r h d U V)
include H

theorem nn : ∀ᶠ i in l, 0 ≤ d i := H.gap.mono fun _ h => h.nn

theorem aligned : Aligned l P A L ρ R r h d (run P ρ r U) (run P ρ r V) :=
  H.left.aligned H.right.toGiven H.gap

theorem miss : Twin l d (fun i => (U i).miss P ρ (r i)) (fun i => (V i).miss P ρ (r i))
    (fun i => R i*loss R r i) :=
  (H.aligned.left_error.comp (newest l)).congr H.left.miss_eq H.right.miss_eq

theorem small : Twin l d (fun i => (U i).miss P ρ (r i)) (fun i => (V i).miss P ρ (r i))
    (fun i => R i*r i) :=
  (H.aligned.left_small.comp (newest l)).congr H.left.miss_eq H.right.miss_eq

theorem drift : Twin l d (fun i => (U i).drift P ρ (r i)) (fun i => (V i).drift P ρ (r i))
    (fun _ => 1) :=
  H.aligned.bias.comp (newest l)

theorem residual : Twin l d (fun i => (U i).residual P ρ (r i))
    (fun i => (V i).residual P ρ (r i)) (fun i => R i*r i) :=
  ((H.aligned.noise.smooth P.χ_smooth).times (H.aligned.variance.comp (newest l))).congr
    H.left.residual_eq H.right.residual_eq

theorem nearby : ∃ C > 0, ∀ᶠ i in l, ((U i).current P ρ (r i)).Nearby
    ((V i).current P ρ (r i)) (C*d i) := by
  obtain ⟨C,hC,he⟩ := H.aligned.nearby H.nn
  exact ⟨C,hC,he.mono fun _ hi => hi 0⟩

variable (hs : ∀ᶠ i in l, (U i).σ = (V i).σ)
include hs

theorem study : Core.Study l P A L ρ R r h d (fun i => (U i).σ^2)
    (run P ρ r U) (run P ρ r V) :=
  ⟨H.aligned,(hs.and H.left.positive).mono fun _ h =>
    ⟨rfl,congrArg (fun x : ℝ => x^2) h.1.symm,sq_pos_of_pos h.2⟩,H.left.scale.pow 2⟩

theorem remainder :
    (fun i => (U i).remainder P ρ (r i)-(V i).remainder P ρ (r i))
      =O[l] fun i => r i*d i := by
  have ho := ((H.study hs).matching.comp (newest l)).diff
  refine IsBigO.divide (g := fun i => (U i).σ^2) ?_
    (H.left.positive.mono fun _ h => (sq_pos_of_pos h).ne')
  refine ho.congr' ?_ (Eventually.of_forall fun i => mul_right_comm (r i) _ _)
  filter_upwards [hs,H.left.positive] with i he hp
  change (U i).drift P ρ (r i)-P.common (U i).σ (r i^2)-
      (U i).σ^2*P.χ (U i).σ*(U i).moment P ρ (r i) -
      ((V i).drift P ρ (r i)-P.common (V i).σ (r i^2)-
      (V i).σ^2*P.χ (V i).σ*(V i).moment P ρ (r i)) = _
  simp only [Peaks.remainder,Peaks.normalized,Peaks.temperature,← he]
  field_simp
  ring

end Paired
end Fit
end KineticCanards.Circuit
