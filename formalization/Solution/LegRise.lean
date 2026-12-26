module
public import Solution.LegRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Realization of the rising equation and its exact damping and source coefficients. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)
variable {K b Rm σ R L N r A s t e h : ℝ}
variable (P : Physical K b Rm)

namespace Leg
variable {P} {X : Leg}

namespace Up
variable (H : X.Up P L R r h)
include H

theorem stiff_bounds (ht : t ∈ seg) :
    X.stiff P r t ∈ Icc (span r R*(1-t)/L) (L*span r R*(1-t)) := by
  rw [H.stiff_eq]
  have hu : 0 ≤ drag (span r R) t := mul_nonneg H.np.le (sub_nonneg.mpr ht.2)
  have hx := (H.profile t ht).x
  exact ⟨le_trans (show span r R*(1-t)/L ≤ 1/L*drag (span r R) t by
    rw [one_div,inv_mul_eq_div]; exact le_rfl) (mul_le_mul_of_nonneg_right hx.1 hu),
    (mul_le_mul_of_nonneg_right hx.2 hu).trans_eq (mul_assoc ..).symm⟩

theorem drive (ht : t ∈ seg) :
    |X.drive t| ≤ L*R+margin L*span r R*layer (relax L) (span r R) t := by
  have hl := H.lp
  have hr := H.pos
  have hh := H.hp
  have hn := H.np
  have hv := (H.scales.layer_bounds ht).1
  have hx := H.ep
  have he : 2*X.E*h*(span r R/R) ≤ margin L*span r R := by
    rw [← mul_div_assoc,div_le_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_right H.hi (mul_pos hh hn).le,
      mul_le_mul_of_nonneg_right H.turn (mul_pos hn hr).le,
      mul_nonneg (mul_pos hl hr).le (mul_pos hh hn).le]
  have hu := H.force t ht
  unfold upLoad at hu
  refine (H.drive_le t).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hu hx.le,
    mul_le_mul_of_nonneg_left H.small hx.le,H.hi,mul_le_mul_of_nonneg_right he hv.le]

theorem forcing (ht : t ∈ seg) {v : ℝ} (hv : v ∈ Icc 0 (3*L)) :
    |X.drive t+X.linear b t*v| ≤ budget L R (span r R) (relax L) t := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hv.1]
  have hh := mul_le_mul (H.linear_bound t) hv.2 hv.1 (mul_pos H.lp H.pos).le
  unfold budget
  linarith only [hh,H.drive ht,mul_le_mul_of_nonneg_right
    (show L ≤ L^2 by nlinarith [H.large]) H.pos.le]

def equation (H : X.Up P L R r h) : Rise L R (span r R) (relax L) where
  X := X.stiff P r
  B := X.ref P
  F := X.drive
  G := X.linear b
  scales := H.scales
  cx := (X.stiff_cont P r).continuousOn
  cb := (X.ref_cont P).continuousOn
  cf := H.drive_cont
  cg := continuousOn_const
  x := fun _ ht => H.stiff_bounds ht
  target := fun t ht => (H.profile t ht).target
  forcing := fun _ ht _ hv => H.forcing ht hv

theorem tame : H.equation.Tame := by
  have hl := H.lp
  refine ⟨?_,H.radius,fun t _ => H.linear_bound t,?_,?_⟩
  · unfold relax
    linarith [show 0 < strength L by unfold strength; positivity]
  · intro t _
    exact (X.deriv_sq P t).differentiableAt.hasDerivAt
  intro t ht
  change |deriv (fun t => X.ref P t^2) t| ≤ _
  rw [(X.deriv_sq P t).deriv,abs_mul,abs_neg,H.angle,one_mul]
  have hh := mul_le_mul_of_nonneg_right (H.profile t ht).slope H.pos.le
  rw [← abs_of_pos H.pos] at hh
  have he : 2*(X.E/|R|)*P.B b (X.σ,X.z t)*right (P.B b) (X.σ,X.z t) =
    (2*X.E*X.ref P t*right (P.B b) (X.atPos t))/R := by
    rw [abs_of_pos H.pos]
    unfold ref atPos
    ring
  rw [he,abs_div,abs_of_pos H.pos,div_mul_cancel₀ _ H.pos.ne'] at hh
  exact hh

theorem solution : H.equation.Solution (X.rising P r) :=
  pick_spec H.equation.exists_solution

theorem turn_eq : Turn (X.riseA P r) (X.riseB P r) (X.rising P r) := H.solution

end Up

def patch (P : Physical K b Rm) (X : Leg) (r : ℝ) : Seam.Patch where
  D := fun t => X.stiff P r t/(X.up P r t+X.ref P t)
  U := fun _ => 2*X.E
  Y := fun t => X.rising P r t-X.ref P t^2

def source (P : Physical K b Rm) (X : Leg) (r t : ℝ) :=
  2*X.s*X.E*((P.flow (X.atPos t)-P.planar X.σ)+b*(X.up P r t-X.ref P t)-X.J t)

theorem Up.fits (H : X.Up P L R r h) :
    Seam.Patch.Fits (1/2) X.s (X.bias-P.planar X.σ) (X.patch P r) (X.source P r) := by
  have hsub : Icc (1/2:ℝ) 1 ⊆ seg := Icc_subset_Icc_left (by norm_num)
  refine ⟨(H.turn_eq.cont.sub ((X.ref_cont P).continuousOn.pow 2)).mono hsub,fun t ht => ?_⟩
  have he := H.equation.dev_deriv H.tame H.solution (hsub (Ioo_subset_Icc_self ht))
  convert! he using 1
  change X.source P r t - X.s*(X.bias-P.planar X.σ)*(2*X.E) - _ =
    X.drive t+X.linear b t*X.up P r t-deriv (fun u => X.ref P u^2) t - _
  rw [(X.deriv_sq P t).deriv]
  congr 1
  unfold source Physical.flow Leg.drive Leg.linear Leg.ref
  ring

end Leg
end KineticCanards.Passage
