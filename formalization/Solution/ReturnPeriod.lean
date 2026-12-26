module
public import Solution.TimedForward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Extension to all real times of a forward solution returning to its initial law. -/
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

theorem positive_shift (hT : 0 < T) (t : ℝ) : ∃ n : ℕ, 0 < t+(n:ℝ)*T := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-t/T)
  exact ⟨n,by linarith only [(div_lt_iff₀ hT).mp hn]⟩

def repeatLaw (hT : 0 < T) (ν : ℝ → Law) (t : ℝ) :=
  ν (t+((positive_shift hT t).choose:ℝ)*T)

structure Returns (K b a ε D T : ℝ) (ν : ℝ → Law) : Prop where
  well : wellPosed K b a ε D
  pos : 0 < T
  fp : FP K b a ε D (Ici 0) ν
  end_eq : ν T = ν 0

namespace Returns
variable (H : Returns K b a ε D T ν)
include H

theorem shift (ht : 0 ≤ t) (n : ℕ) : ν (t+(n:ℝ)*T) = ν t := by
  have he := H.fp.restart (.forward 0) (Ici_subset_Ici.mpr H.pos.le)
  have hh := forward_eq H.well he H.fp (by simpa using H.end_eq)
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := H.pos
    have hp : 0 ≤ t+(n:ℝ)*T := by positivity
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (hh hp).trans ih

theorem shift_eq {n : ℕ} (ht : 0 ≤ t+(n:ℝ)*T) :
    repeatLaw H.pos ν t = ν (t+(n:ℝ)*T) := by
  have hp := (positive_shift H.pos t).choose_spec
  unfold repeatLaw
  exact (H.shift hp.le n).symm.trans <| (congrArg ν (add_right_comm ..)).trans (H.shift ht _)

theorem nonneg (ht : 0 ≤ t) : repeatLaw H.pos ν t = ν t := by
  simpa using H.shift_eq (t := t) (n := 0) (by simpa)

theorem periodic : Function.Periodic (repeatLaw H.pos ν) T := by
  intro s
  obtain ⟨n,hn⟩ := positive_shift H.pos s
  have hp := H.pos
  rw [H.shift_eq (t := s+T) (n := n) (by linarith),
    H.shift_eq (t := s) (n := n+1) (by push_cast; linarith)]
  congr 1
  push_cast
  ring

theorem continuous : lawContinuous univ (repeatLaw H.pos ν) := by
  apply lawContinuous_iff.mpr
  intro t _
  obtain ⟨n,hn⟩ := positive_shift H.pos t
  have hc := (lawContinuous_iff.mp H.fp.1).continuousAt (Ici_mem_nhds hn)
  apply ContinuousAt.continuousWithinAt
  refine (hc.comp (f := fun s => s+(n:ℝ)*T) (continuousAt_id.add continuousAt_const)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show -((n:ℝ)*T) < t by linarith)] with s hs
  simp only [Function.comp_apply,H.shift_eq (t := s) (n := n) (by linarith)]

theorem entire : FP K b a ε D univ (repeatLaw H.pos ν) := by
  refine LinearFP.fp ⟨H.continuous,fun φ hf s _ t _ => ?_⟩
  obtain ⟨n,hn⟩ := positive_shift H.pos (min s t)
  have hs : 0 ≤ s+(n:ℝ)*T := by linarith [min_le_left s t]
  have ht : 0 ≤ t+(n:ℝ)*T := by linarith [min_le_right s t]
  have he := H.fp.evolves (.forward 0) hf _ hs _ ht
  rw [← intervalIntegral.integral_comp_add_right] at he
  rw [observable,observable,H.shift_eq hs,H.shift_eq ht]
  refine he.trans (intervalIntegral.integral_congr ?_)
  intro u hu
  have hv : 0 ≤ u+(n:ℝ)*T := by
    linarith [show min s t ≤ u from hu.1]
  simp only [applied,observable,H.shift_eq hv]

end Returns

open Classical in
def circuit (K b a ε D T : ℝ) (p : Law) : ℝ → Law :=
  if h : ∃ μ : ℝ → Law, μ 0 = p ∧ Function.Periodic μ T ∧ FP K b a ε D univ μ
  then h.choose else fun _ => p

theorem Returns.circuit_spec (H : Returns K b a ε D T ν) {p : Law} (hp : ν 0 = p) :
    let μ := circuit K b a ε D T p
    μ 0 = p ∧ Function.Periodic μ T ∧ FP K b a ε D univ μ := by
  have he : ∃ μ : ℝ → Law, μ 0 = p ∧ Function.Periodic μ T ∧ FP K b a ε D univ μ :=
    ⟨repeatLaw H.pos ν,(H.nonneg le_rfl).trans hp,H.periodic,H.entire⟩
  simp only [circuit,dite_eq_left he]
  exact he.choose_spec

end KineticCanards.Circuit
