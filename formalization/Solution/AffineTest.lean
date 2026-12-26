module
public import Solution.PhysicalComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pullback of second-order test functions by the affine coordinate change. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable {μ ν : ProbabilityMeasure Plane} {γ : ProbabilityMeasure Duo}
variable {m n a c τ : ℝ}

variable {φ : Plane → ℝ} {F : ℝ → Plane} {s : ℝ} {p v : Plane}

def stretch (σ r : ℝ) : Plane →L[ℝ] Plane :=
  (axis 0).smulRight (point σ 0) + (axis 1).smulRight (point 0 (σ*r))

theorem stretch_eq (σ r : ℝ) (q : Plane) :
    stretch σ r q = point (σ*q 0) (σ*r*q 1) := by
  ext i
  fin_cases i <;> simp [stretch,axis,mul_comm]

theorem frame_eq (σ r m n : ℝ) (q : Plane) :
    frame σ r m n q = point m n + stretch σ r q := by
  ext i
  fin_cases i <;> simp [stretch_eq,U,V]

theorem point_axis (q : Plane) :
    q = q 0 • point 1 0 + q 1 • point 0 1 := by
  ext i
  fin_cases i <;> simp

theorem D₁_eq (φ : Plane → ℝ) (p v : Plane) :
    D₁ φ p v = v 0*dV φ p + v 1*dW φ p := by
  conv_lhs => rw [point_axis v]
  rw [D₁,map_add,map_smul,map_smul]
  rfl

theorem D₂_eq (h : Test φ) (p : Plane) :
    D₂ φ p (point 1 0) = dV (dV φ) p := by
  have he := Probe.test (h.diff (point 1 0))
  simpa only [zero_smul,add_zero] using!
    ((Probe.test h).along₂ p (point 1 0) 0).unique (he.along p (point 1 0) 0)

namespace Probe
variable (h : Probe φ)
include h

theorem affine_one (p : Plane) (L : Plane →L[ℝ] Plane) (z v : Plane) :
    D₁ (fun z => φ (p+L z)) z v = D₁ φ (p+L z) (L v) := by
  apply once (h.smooth.comp (contDiff_const.add L.contDiff))
  simp only [Function.comp_def,map_add,map_smul,← add_assoc]
  simpa using! h.along (p+L z) (L v) 0

theorem affine_two (p : Plane) (L : Plane →L[ℝ] Plane) (z v : Plane) :
    D₂ (fun z => φ (p+L z)) z v = D₂ φ (p+L z) (L v) := by
  apply twice (h.smooth.comp (contDiff_const.add L.contDiff))
  simp only [Function.comp_def,h.affine_one,map_add,map_smul,← add_assoc]
  simpa using! h.along₂ (p+L z) (L v) 0

theorem affine (p : Plane) (L : Plane →L[ℝ] Plane) : Probe (fun z => φ (p+L z)) := by
  have hL := linear_bound L
  have hg := (Moderate.const p).add hL
  have hh := (Moderate.identity (E := Plane × Plane))
  refine ⟨h.smooth.comp (contDiff_const.add L.contDiff),hg.comp h.basic,?_,?_⟩
  · simp only [h.affine_one]; exact h.lift₁ (hh.fst.comp hg) (hh.snd.comp hL)
  simp only [h.affine_two]; exact h.lift₂ (hh.fst.comp hg) (hh.snd.comp hL)

theorem pull (σ r m n : ℝ) : Probe (fun p => φ (frame σ r m n p)) := by
  simp only [frame_eq]
  exact h.affine _ _

end Probe

end KineticCanards.Response
