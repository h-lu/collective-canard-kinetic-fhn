module
public import Solution.FittedRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Amplitude error and its divided differences, including widely separated radii. -/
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

open Branch (slab broad)
namespace Region
variable (H : Region P ρ B h r M c C N)
include H

theorem coarse (hD : D ∈ slab K b (h^2) (r^2)) (hE : E ∈ slab K b (h^2) (r^2))
    (hR : R ∈ broad M (r^2)) :
    |(model P ρ r).drift D R - (model P ρ r).drift E R| ≤ N*|√D-√E| :=
  (H.change hD hE hR).drift.trans (mul_le_mul_of_nonneg_right H.larger (abs_nonneg _))

theorem amp (hD : D ∈ slab K b (h^2) (r^2)) (hR : R ∈ broad M (r^2)) :
    |(model P ρ r).error K D R| ≤ N*r^2*|log (r^2)|/R := by
  have hg := H.fixed hD hR
  rw [hg.error]
  exact hg.data.error.trans <| div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H.larger (sq_nonneg _))
      (abs_nonneg _)) (H.radius hR).1.le

theorem ampD (hD : D ∈ slab K b (h^2) (r^2)) (hE : E ∈ slab K b (h^2) (r^2))
    (hR : R ∈ broad M (r^2)) :
    |(model P ρ r).error K D R - (model P ρ r).error K E R| ≤ N*|√D-√E| := by
  rw [(H.fixed hD hR).error,(H.fixed hE hR).error]
  refine (H.change hD hE hR).miss.trans ?_
  have he : R*r ≤ 2 := (mul_le_of_le_one_right (H.radius hR).1.le H.rate.2).trans
    ((H.radius hR).2.trans P.radius.2).le
  rw [← mul_assoc C (R*r)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left he H.pos.le).trans
    (by linarith only [H.upper])) (abs_nonneg _)

theorem ampR (hD : D ∈ slab K b (h^2) (r^2)) (hR : R ∈ broad M (r^2))
    (hS : S ∈ broad M (r^2)) (h : R < S) :
    |(model P ρ r).error K D S - (model P ρ r).error K D R| ≤ (S-R)/4 := by
  have h₁ := H.fixed hD hR
  have h₂ := H.fixed hD hS
  rw [h₁.error,h₂.error]
  have hs := (H.radius hS).1
  have hc := H.pos
  have hr := H.rate.1
  have hn := mul_le_mul_of_nonneg_right H.small (sub_nonneg.mpr h.le)
  rcases le_total (S/2) R with ha|ha
  · have he := (H.joint_change hD hD hR hS ⟨ha,by linarith⟩).miss
    rw [abs_sub_comm]
    refine he.trans ?_
    rw [sub_self,abs_zero,zero_add,abs_sub_comm,abs_of_pos (sub_pos.mpr h),
      mul_comm S r,mul_assoc r S,mul_div_cancel₀ _ hs.ne']
    linarith only [hn,mul_pos hc (mul_pos hr (sub_pos.mpr h))]
  refine (abs_sub _ _).trans ((add_le_add h₂.data.small h₁.data.small).trans ?_)
  have ht := mul_le_mul_of_nonneg_left (show S+R ≤ 3*(S-R) by linarith) (mul_pos hc hr).le
  linarith only [hn,ht]

theorem near (hD : D ∈ slab K b (h^2) (r^2)) (hR : R ∈ broad M (r^2))
    (hK : 128 ≤ K) (hd : 0 < D) (ht : t ∈ Icc 0 (lap P ρ r D R).period) :
    W₂ ((model P ρ r).cycle D R |>.μ t) (Gibbs.base hK hd (Tilt.fold K D)) ≤ N*R :=
  ((H.fixed hD hR).near hK hd ht).trans (mul_le_mul_of_nonneg_right H.larger (H.radius hR).1.le)

theorem rise (hD : D ∈ slab K b (h^2) (r^2)) (hR : R ∈ broad M (r^2))
    (hK : 128 ≤ K) (hd : 0 < D) (ht : t ∈ Icc 0 (lap P ρ r D R).peak) :
    W₂ ((model P ρ r).cycle D R |>.μ t)
      (Gibbs.base hK hd (x ((model P ρ r).cycle D R |>.μ t))) ≤ N*√(r^2*D) :=
  ((H.fixed hD hR).rise hK hd ht).trans (mul_le_mul_of_nonneg_right H.larger (sqrt_nonneg _))

end Region
end Fit
end KineticCanards.Circuit
