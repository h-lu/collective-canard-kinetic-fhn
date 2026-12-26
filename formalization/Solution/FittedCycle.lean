module
public import Solution.HistoryRealized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Cycles at prescribed diffusivity, with the trough as the initial phase. -/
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

def lap (P : Physical K b Rm) (ρ r D R : ℝ) :=
  (repeatPeak (√D) R).current P ρ r

def model (P : Physical K b Rm) (ρ r : ℝ) : Branch.Model :=
  ⟨fun D R => (repeatPeak (√D) R).drift P ρ r,fun D R => (lap P ρ r D R).cycle⟩

structure Fixed (P : Physical K b Rm) (ρ r R C D : ℝ) : Prop where
  rate : 0 < r
  noise : 0 < D
  data : Report P ρ r R C (repeatPeak (√D) R)

namespace Fixed
variable (H : Fixed P ρ r R C D)
include H

theorem closed : (lap P ρ r D R).Closed := H.data.closed rfl

theorem noise_eq : (lap P ρ r D R).D = D := sq_sqrt H.noise.le

theorem cell : (lap P ρ r D R).a = (model P ρ r).cell K b (r^2) D R := by
  change Tilt.offset K b ((√D)^2) - _ = Tilt.offset K b D - _
  rw [sq_sqrt H.noise.le]
  rfl

theorem peak : (model P ρ r).peak D R = (repeatPeak (√D) R).topLaw P ρ r :=
  H.closed.peak_eq

theorem error : (model P ρ r).error K D R = (repeatPeak (√D) R).miss P ρ r := by
  have he : (lap P ρ r D R).cycle.osc = R+(repeatPeak (√D) R).depth P ρ r :=
    H.data.terrain.osc H.closed
  change (lap P ρ r D R).cycle.osc - (R+Tilt.landing K D R) =
    (repeatPeak (√D) R).depth P ρ r-Tilt.landing K ((√D)^2) R
  rw [he,sq_sqrt H.noise.le,add_sub_add_left_eq_sub]

theorem shape (d : ℝ) : Branch.Shape K b d (r^2) D R (model P ρ r) := by
  have ht : (lap P ρ r D R).Terrain R ((repeatPeak (√D) R).depth P ρ r) := H.data.terrain
  refine ⟨H.noise_eq,H.closed.split,H.closed.spec.2.1,?_,ht.peak H.closed,
    (ht.trough H.closed).trans_lt (neg_neg_of_pos ht.pos),ht.increase H.closed,
    ht.decrease H.closed⟩
  have hh := H.closed.spec.2.2
  rw [H.noise_eq,H.cell] at hh
  exact hh

theorem reference (hK : 128 ≤ K) (hD : 0 < D) (m : ℝ) :
    referenceLaw P.strong (√D) m = Gibbs.base hK hD m := by
  rw [referenceLaw_eq _ (sq_pos_of_pos (sqrt_pos.mpr H.noise))]
  congr 1
  exact sq_sqrt H.noise.le

theorem near (hK : 128 ≤ K) (hD : 0 < D) (ht : t ∈ Icc 0 (lap P ρ r D R).period) :
    W₂ ((model P ρ r).cycle D R |>.μ t) (Gibbs.base hK hD (Tilt.fold K D)) ≤ C*R := by
  obtain ⟨j,s,hs,rfl⟩ := H.closed.all_cover ht
  change W₂ ((lap P ρ r D R).cycle.μ _) _ ≤ _
  rw [H.closed.trace j hs,← H.reference hK hD]
  have hv := H.data.near j s hs
  change W₂ ((lap P ρ r D R).μ j s)
    (referenceLaw P.strong (√D) (Tilt.fold K ((√D)^2))) ≤ _ at hv
  rwa [sq_sqrt H.noise.le] at hv

theorem rise (hK : 128 ≤ K) (hD : 0 < D) (ht : t ∈ Icc 0 (lap P ρ r D R).peak) :
    W₂ ((model P ρ r).cycle D R |>.μ t)
      (Gibbs.base hK hD (x ((model P ρ r).cycle D R |>.μ t))) ≤ C*√(r^2*D) := by
  obtain ⟨j,hj,s,hs,rfl⟩ := H.closed.up_cover ht
  change W₂ ((lap P ρ r D R).cycle.μ _)
    (Gibbs.base hK hD (x ((lap P ρ r D R).cycle.μ _))) ≤ _
  rw [H.closed.trace j hs,← H.reference hK hD,sqrt_mul (sq_nonneg _),sqrt_sq H.rate.le,
    mul_comm r (√D)]
  exact H.data.rise j hj s hs

end Fixed
end Fit
end KineticCanards.Circuit
