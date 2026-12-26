module
public import Solution.FittedCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One slab of diffusivities and radii with uniform estimates for the prescribed-diffusivity model. -/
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

structure Region (P : Physical K b Rm) (ρ B h r M c C N : ℝ) : Prop where
  inside : M < Rm
  pos : 0 < C
  upper : 2*C ≤ N
  scale : C ≤ c*N
  rate : r ∈ Ioc (0:ℝ) 1
  small : 12*C*r ≤ 1
  noise : ∀ D ∈ slab K b (h^2) (r^2), 0 < D ∧ √D ≤ h ∧ r ≤ B*√D
  data : ∀ R ∈ broad M (r^2), Batch P ρ B h r R C
  coeff : ∀ D ∈ slab K b (h^2) (r^2), ∀ R ∈ broad M (r^2),
    P.Estimates (√D) R (P.χ (√D)) c N

namespace Region
variable (H : Region P ρ B h r M c C N)
include H

theorem larger : C ≤ N := by linarith [H.pos,H.upper]
theorem bound_pos : 0 < N := H.pos.trans_le H.larger

theorem radius (hR : R ∈ broad M (r^2)) : R ∈ Ioo 0 Rm :=
  ⟨Branch.broad_pos (sq_pos_of_pos H.rate.1) hR,hR.2.trans_lt H.inside⟩

theorem usable (hD : D ∈ slab K b (h^2) (r^2)) (hR : R ∈ broad M (r^2))
    (hs : R ∈ Icc (S/2) (2*S)) :
    Usable Rm B h r S (repeatPeak (√D) R) := by
  obtain ⟨hd,hh,hb⟩ := H.noise D hD
  exact ⟨⟨(abs_of_nonneg (sqrt_nonneg _)).trans_le hh,fun _ =>
    ⟨Ioo_subset_Ioc_self (H.radius hR),hs⟩⟩,sqrt_pos.mpr hd,hb⟩

theorem base (hD : D ∈ slab K b (h^2) (r^2)) (hR : R ∈ broad M (r^2)) :
    Usable Rm B h r R (repeatPeak (√D) R) := by
  have hp := (H.radius hR).1
  exact H.usable hD hR ⟨by linarith,by linarith⟩

theorem fixed (hD : D ∈ slab K b (h^2) (r^2)) (hR : R ∈ broad M (r^2)) :
    Fixed P ρ r R C D :=
  ⟨H.rate.1,(H.noise D hD).1,(H.data R hR).single _ (H.base hD hR)⟩

theorem history (hD : D ∈ slab K b (h^2) (r^2)) (hR : R ∈ broad M (r^2)) :
    Nonempty (History.Input K b ((model P ρ r).cell K b (r^2) D R)
      (r^2) D R c N ((model P ρ r).drift D) ((model P ρ r).peak D R)) := by
  have he := (H.data R hR).input (H.base hD hR) (H.radius hR) H.pos H.rate.1
    (H.coeff D hD R hR) H.bound_pos H.upper H.scale
  rw [sq_sqrt (H.noise D hD).1.le] at he
  rw [(H.fixed hD hR).peak]
  exact he

theorem joint_change (hD : D ∈ slab K b (h^2) (r^2)) (hE : E ∈ slab K b (h^2) (r^2))
    (hR : R ∈ broad M (r^2)) (hS : S ∈ broad M (r^2)) (h : R ∈ Icc (S/2) (2*S)) :
    Changes P ρ r S C (|√D-√E| + |R-S|/S) (repeatPeak (√D) R) (repeatPeak (√E) S) := by
  have hs := (H.radius hS).1
  apply (H.data S hS).pair _ _ _ (H.usable hD hR h) (H.base hE hS)
  refine ⟨by positivity,le_add_of_nonneg_right (by positivity),fun _ => ?_⟩
  rw [mul_add,mul_div_cancel₀ _ hs.ne']
  exact le_add_of_nonneg_left (by positivity)

theorem change (hD : D ∈ slab K b (h^2) (r^2)) (hE : E ∈ slab K b (h^2) (r^2))
    (hR : R ∈ broad M (r^2)) :
    Changes P ρ r R C |√D-√E| (repeatPeak (√D) R) (repeatPeak (√E) R) := by
  have hr := (H.radius hR).1
  simpa using H.joint_change hD hE hR hR ⟨by linarith,by linarith⟩

theorem nearby (hD : D ∈ slab K b (h^2) (r^2)) (hE : E ∈ slab K b (h^2) (r^2))
    (hR : R ∈ broad M (r^2)) (hS : S ∈ broad M (r^2)) (h : R ∈ Icc (S/2) (2*S)) :
    (lap P ρ r D R).Nearby (lap P ρ r E S) (C*(|√D-√E| + |R-S|/S)) :=
  (H.joint_change hD hE hR hS h).nearby

end Region
end Fit
end KineticCanards.Circuit
