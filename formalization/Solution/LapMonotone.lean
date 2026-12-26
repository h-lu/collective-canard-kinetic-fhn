module
public import Solution.TapeLap
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Strict monotonicity in physical time, including the junction at the fold. -/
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

variable {c g f : ℝ → ℝ} {μ ν : ℝ → Law} {a ε D T m u v : ℝ}

namespace Lap
variable {Z : Lap}

namespace Valid
variable (H : Z.Valid)
include H

theorem increase (ha : ∀ j : Stage, j.rising = true → StrictMonoOn (f ∘ Z.atTime j) seg) :
    StrictMonoOn f (Icc 0 Z.peak) := by
  have step (j : Stage) (hj : j.rising = true) :
      StrictMonoOn f (Icc (Z.start j) (Z.start j+Z.time j)) := by
    intro a ha' b hb' hab
    obtain ⟨s,hs,rfl⟩ := H.cover ha'
    obtain ⟨t,ht,rfl⟩ := H.cover hb'
    exact ha j hj hs ht (((H.strict j).lt_iff_lt hs ht).mp hab)
  have he : StrictMonoOn f (Icc 0 (Z.time uL)) := by simpa [start] using step uL rfl
  have h₁ := (H.time_pos uL).le
  have h₂ : Z.time uL ≤ Z.peak := le_add_of_nonneg_right (H.time_pos uR).le
  rw [← Icc_union_Icc_eq_Icc h₁ h₂]
  exact he.union (step uR rfl) (isGreatest_Icc h₁) (isLeast_Icc h₂)

theorem decrease (ha : ∀ j : Stage, j.rising = false → StrictAntiOn (f ∘ Z.atTime j) seg) :
    StrictAntiOn f (Icc Z.peak Z.period) := by
  have step (j : Stage) (hj : j.rising = false) :
      StrictAntiOn f (Icc (Z.start j) (Z.start j+Z.time j)) := by
    intro a ha' b hb' hab
    obtain ⟨s,hs,rfl⟩ := H.cover ha'
    obtain ⟨t,ht,rfl⟩ := H.cover hb'
    exact ha j hj hs ht (((H.strict j).lt_iff_lt hs ht).mp hab)
  have h₁ : Z.peak ≤ Z.last := le_add_of_nonneg_right (H.time_pos dR).le
  have h₂ : Z.last ≤ Z.period := le_add_of_nonneg_right (H.time_pos dL).le
  rw [← Icc_union_Icc_eq_Icc h₁ h₂]
  exact (step dR rfl).union (step dL rfl) (isGreatest_Icc h₁) (isLeast_Icc h₂)

end Valid
end Lap

variable {Y : Leg}

theorem up_height (he : 0 < Y.E) (ha : Y.s = j.sign) (hj : j.rising = true) :
    StrictMonoOn (Y.height j) seg := by
  intro a ha' b hb' hab
  cases j <;> simp only [rising] at hj <;> try contradiction
  · simp only [Leg.height,Leg.z,ha,sign,Stage.coord,Stage.root,neg_mul,one_mul,neg_mul,
      neg_lt_neg_iff,mul_lt_mul_iff_right₀ he,sub_lt_sub_iff_left]
    exact (sq_lt_sq₀ ha'.1 hb'.1).mpr hab
  simp only [Leg.height,Leg.z,ha,sign,Stage.coord,Stage.root,one_mul,
    mul_lt_mul_iff_right₀ he,sub_lt_sub_iff_left]
  exact (sq_lt_sq₀ (sub_nonneg.mpr hb'.2) (sub_nonneg.mpr ha'.2)).mpr (sub_lt_sub_left hab _)

theorem down_height (he : 0 < Y.E) (ha : Y.s = j.sign) (hj : j.rising = false) :
    StrictAntiOn (Y.height j) seg := by
  intro a ha' b hb' hab
  cases j <;> simp only [rising] at hj <;> try contradiction
  · simp only [Leg.height,Leg.z,ha,sign,Stage.coord,Stage.root,one_mul,
      mul_lt_mul_iff_right₀ he,sub_lt_sub_iff_left]
    exact (sq_lt_sq₀ ha'.1 hb'.1).mpr hab
  simp only [Leg.height,Leg.z,ha,sign,Stage.coord,Stage.root,neg_mul,one_mul,neg_mul,
    neg_lt_neg_iff,mul_lt_mul_iff_right₀ he,sub_lt_sub_iff_left]
  exact (sq_lt_sq₀ (sub_nonneg.mpr hb'.2) (sub_nonneg.mpr ha'.2)).mpr (sub_lt_sub_left hab _)

end KineticCanards.Circuit
