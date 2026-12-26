module
public import Solution.InverseClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Gluing a time-changed piece to a given forward solution. -/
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

def append (c : ℝ → ℝ) (μ ν : ℝ → Law) (t : ℝ) :=
  if t ≤ total c then μ (locate c t) else ν (t-total c)

theorem append_right (he : μ 1 = ν 0) (H : Timer c) (ht : total c ≤ t) :
    append c μ ν t = ν (t-total c) := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    have h₁ := H.left (by simp : (1:ℝ) ∈ seg)
    rw [stamp_one] at h₁
    rw [append,ite_eq_left le_rfl,h₁,sub_self,he]
  rw [append,ite_eq_right (not_le.mpr ht)]

theorem append_stamp (H : Timer c) (hs : s ∈ seg) :
    append c μ ν (stamp c s) = μ s := by
  rw [append,ite_eq_left (H.mem hs).2,H.left hs]

theorem append_zero (H : Timer c) : append c μ ν 0 = μ 0 := by
  simpa using append_stamp (μ := μ) (ν := ν) H (by simp : (0:ℝ) ∈ seg)

namespace Timed
variable (H : Timed K b a ε D c μ)
include H

theorem append_cont (he : μ 1 = ν 0) (hf : FP K b a ε D (Ici 0) ν) :
    lawContinuous (Ici 0) (append c μ ν) := by
  have h₀ : ContinuousOn (asP2 ∘ append c μ ν) (Icc 0 (total c)) := by
    refine ((lawContinuous_iff.mp H.cont).comp H.timer.inverse
      (fun _ ht => H.timer.inverse_mem ht)).congr ?_
    intro t ht
    simp only [Function.comp_apply,append,ite_eq_left ht.2]
  have h₁ : ContinuousOn (asP2 ∘ append c μ ν) (Ici (total c)) := by
    have ht : ContinuousOn (fun t => t-total c) (Ici (total c)) := by fun_prop
    refine ((lawContinuous_iff.mp hf.1).comp ht (fun _ hs => sub_nonneg.mpr hs)).congr ?_
    intro t ht
    simp only [Function.comp_apply,append_right he H.timer ht]
  refine lawContinuous_iff.mpr ((h₀.union_of_isClosed h₁ isClosed_Icc isClosed_Ici).mono ?_)
  exact fun t ht => (le_total t _).imp (fun h => ⟨ht,h⟩) (fun h => h)

theorem primitive (ν : ℝ → Law) {φ : Plane → ℝ} (hφ : Test φ)
    (hg : Continuous g) (he : ∀ t ≥ 0, g t = source K b a ε D φ (append c μ ν t))
    (ht : t ∈ Icc 0 (total c)) :
    observable (append c μ ν) φ t-observable (append c μ ν) φ 0 = integralPath g t := by
  obtain ⟨s,hs,rfl⟩ := H.timer.onto ht
  let F := fun s => observable μ φ s - integralPath g (stamp c s)
  have h₁ := H.runs φ hφ
  have hc : ContinuousOn F seg :=
    h₁.cont.sub ((integral_cont hg).comp H.timer.continuous).continuousOn
  have hd (u : ℝ) (hu : u ∈ Ioo 0 s) : HasDerivAt F 0 u := by
    have hv : u ∈ middle := ⟨hu.1,hu.2.trans_le hs.2⟩
    have hi := Ioo_subset_Icc_self hv
    have hl := (integral_deriv hg _).comp u (H.timer.deriv hi)
    refine ((h₁.deriv u hv).sub hl).congr_deriv ?_
    rw [he _ (H.timer.mem hi).1,append_stamp H.timer hi]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hc.mono (Icc_subset_Icc_right hs.2)) hd intervalIntegrable_const
  rw [observable,observable,append_stamp H.timer hs,append_zero H.timer]
  have h₀ : integralPath g 0 = 0 := by simp [integralPath]
  simp only [F,observable,intervalIntegral.integral_zero,stamp_zero,h₀,sub_zero] at h
  linarith

end Timed
end KineticCanards.Circuit
