module
public import Solution.Lap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Global periodic solution and identification of its trace on each of the four arcs. -/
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

namespace Closed
variable (H : Z.Closed)
include H

theorem follow (hf : FP Z.K Z.b Z.a Z.ε Z.D (Ici 0) ν) (h₀ : ν 0 = Z.μ uL 0)
    (j : Stage) (hs : s ∈ seg) : ν (Z.atTime j s) = Z.μ j s := by
  have step (k : Stage) (ht : 0 ≤ Z.start k) (he : ν (Z.start k) = Z.μ k 0)
      {v : ℝ} (hv : v ∈ seg) : ν (Z.atTime k v) = Z.μ k v :=
    (H.pieces k).follow H.well hf ht he hv
  have he : (1:ℝ) ∈ seg := by simp
  have h₁ := @step uL le_rfl h₀
  have h₂ := @step uR (H.time_pos uL).le (by
    simpa only [at_one,start,zero_add] using (h₁ he).trans H.up)
  have h₃ := @step dR H.peak_pos.le (by
    simpa only [at_one,start,peak] using (h₂ he).trans H.high)
  have h₄ := @step dL H.last_pos.le (by
    simpa only [at_one,start,last] using (h₃ he).trans H.down)
  cases j
  · exact h₃ hs
  · exact h₄ hs
  · exact h₁ hs
  exact h₂ hs

theorem spec : Z.cycle.μ 0 = Z.μ uL 0 ∧ Function.Periodic Z.cycle.μ Z.period ∧
    FP Z.K Z.b Z.a Z.ε Z.D univ Z.cycle.μ := by
  obtain ⟨ν,h₀,hf,_⟩ := H.well (Z.μ uL 0)
  have ret : Returns Z.K Z.b Z.a Z.ε Z.D Z.period ν :=
    ⟨H.well,H.period_pos,hf,by
      simpa only [at_one,start,period] using
        (H.follow hf h₀ dL (by simp : (1:ℝ) ∈ seg)).trans (H.low.trans h₀.symm)⟩
  exact ret.circuit_spec h₀

theorem trace (j : Stage) (hs : s ∈ seg) : Z.cycle.μ (Z.atTime j s) = Z.μ j s := by
  have hf : FP Z.K Z.b Z.a Z.ε Z.D (Ici 0) Z.cycle.μ := by
    simpa using H.spec.2.2.restart .entire (subset_univ (Ici 0))
  exact H.follow hf H.spec.1 j hs

theorem peak_eq : Z.cycle.μ Z.peak = Z.μ uR 1 := by
  simpa only [at_one,start,peak] using H.trace uR (by simp : (1:ℝ) ∈ seg)

end Closed
end Lap
end KineticCanards.Circuit
