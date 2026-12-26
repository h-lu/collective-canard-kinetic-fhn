module
public import Solution.PhysicalTracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A positive continuous time element defines a strictly increasing physical clock. -/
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

def stamp (c : ℝ → ℝ) := integralPath (Speed.lift c)

@[simp] theorem stamp_zero (c : ℝ → ℝ) : stamp c 0 = 0 := by simp [stamp,integralPath]
theorem stamp_eq (c : ℝ → ℝ) (ht : t ∈ seg) :
    stamp c t = ∫ s in (0:ℝ)..t, c s := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  exact fun s hs => Speed.lift_eq _ ⟨hs.1,hs.2.trans ht.2⟩

@[simp] theorem stamp_one (c : ℝ → ℝ) : stamp c 1 = total c := stamp_eq _ (by simp)

structure Timer (c : ℝ → ℝ) : Prop where
  cont : ContinuousOn c seg
  pos : ∀ t ∈ seg, 0 < c t

theorem Timed.timer (H : Timed K b a ε D c μ) : Timer c := ⟨H.clock,H.pos⟩

def locate (c : ℝ → ℝ) := Function.invFunOn (stamp c) seg

namespace Timer
variable (H : Timer c)
include H

theorem positive : 0 < total c := total.pos H.cont H.pos
theorem continuous : Continuous (stamp c) := integral_cont (Speed.lift_cont H.cont)
theorem deriv (ht : t ∈ seg) : HasDerivAt (stamp c) (c t) t := by
  rw [← Speed.lift_eq c ht]
  exact integral_deriv (Speed.lift_cont H.cont) t

theorem strict : StrictMonoOn (stamp c) seg := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) H.continuous.continuousOn
  intro s hs
  rw [(H.deriv (interior_subset hs)).deriv]
  exact H.pos _ (interior_subset hs)

theorem mem (hs : s ∈ seg) : stamp c s ∈ Icc 0 (total c) := by
  simpa only [stamp_zero,stamp_one,mem_Icc] using And.intro
    (H.strict.monotoneOn (by simp : (0:ℝ) ∈ seg) hs hs.1)
    (H.strict.monotoneOn hs (by simp : (1:ℝ) ∈ seg) hs.2)

theorem onto (ht : t ∈ Icc 0 (total c)) : ∃ s ∈ seg, stamp c s = t :=
  intermediate_value_Icc zero_le_one H.continuous.continuousOn (by simpa using ht)

theorem left (hs : s ∈ seg) : locate c (stamp c s) = s :=
  H.strict.injOn.leftInvOn_invFunOn hs

theorem right (ht : t ∈ Icc 0 (total c)) : stamp c (locate c t) = t :=
  Function.invFunOn_eq (H.onto ht)

theorem inverse_mem (ht : t ∈ Icc 0 (total c)) : locate c t ∈ seg :=
  Function.invFunOn_mem (H.onto ht)

theorem lower (hm : ∀ t ∈ seg, m ≤ c t) (hs : s ∈ seg) (ht : t ∈ seg) (hst : s ≤ t) :
    (t-s)*m ≤ stamp c t-stamp c s := by
  have he := (Speed.lift_cont H.cont).intervalIntegrable (μ := volume)
  unfold stamp integralPath
  rw [← intervalIntegral.integral_add_adjacent_intervals (he 0 s) (he s t),add_sub_cancel_left]
  have h := intervalIntegral.integral_mono_on hst
    (intervalIntegrable_const (c := m)) (he s t) (fun u hu => by
      have hi : u ∈ seg := ⟨hs.1.trans hu.1,hu.2.trans ht.2⟩
      rw [Speed.lift_eq c hi]
      exact hm _ hi)
  simpa using h

theorem inverse : ContinuousOn (locate c) (Icc 0 (total c)) := by
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (by simp : (seg).Nonempty) H.cont
  have hp := H.pos z hz
  have he (s t : ℝ) (hs : s ∈ seg) (ht : t ∈ seg) :
      dist s t*c z ≤ dist (stamp c s) (stamp c t) := by
    simp only [Real.dist_eq]
    rcases le_total s t with h|h
    · rw [abs_sub_comm s t,abs_sub_comm (stamp c s),abs_of_nonneg (sub_nonneg.mpr h)]
      exact (H.lower (fun _ hi => hm hi) hs ht h).trans (le_abs_self _)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (H.lower (fun _ hi => hm hi) ht hs h).trans (le_abs_self _)
  intro s hs
  apply Metric.continuousWithinAt_iff.mpr
  intro δ hδ
  refine ⟨δ*c z,mul_pos hδ hp,fun t ht h => ?_⟩
  have hh := he _ _ (H.inverse_mem ht) (H.inverse_mem hs)
  rw [H.right ht,H.right hs] at hh
  exact (mul_lt_mul_iff_left₀ hp).mp (hh.trans_lt h)

end Timer
end KineticCanards.Circuit
