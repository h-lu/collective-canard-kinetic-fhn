module
public import Solution.RestoreGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The exact weak equation on a single time-changed segment. -/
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

def source (K b a ε D : ℝ) (φ : Plane → ℝ) (μ : Law) :=
  ∫ p, spatial K b a ε D (x μ) φ p ∂μ.val

structure Timed (K b a ε D : ℝ) (c : ℝ → ℝ) (μ : ℝ → Law) : Prop where
  clock : ContinuousOn c seg
  pos : ∀ t ∈ seg, 0 < c t
  cont : lawContinuous seg μ
  runs : ∀ φ, Test φ → Runs c (observable μ φ) (fun t => source K b a ε D φ (μ t))

variable {a : ℝ} {u : Slice} {N : ℝ → ℝ} {i : ℕ}

def translated (K b : ℝ) (u : Slice) (i : ℕ) (N : ℝ → ℝ) (t : ℝ) :=
  project (u.law K b i t) u.input.σ u.input.r (u.input.x i t) (N t)

theorem timed (Q : Params K b) (H : u.path.Valid)
    (hu : ∀ t ∈ seg, mean (u.law K b i t) Response.U = 0)
    (hn : ContinuousOn N seg)
    (he : ∀ t ∈ middle, HasDerivAt (fun s => point (u.input.x i s) (N s))
      (u.input.c i t • meanField b a u.input.σ u.input.r (u.input.x i t) (N t)
        (input u.input (u.law K b) i t)) t) :
    Timed K b a (u.input.r^2) (u.input.σ^2) (u.input.c i) (translated K b u i N) := by
  have E := Slice.saturated Q H
  have hc := Slice.continuous Q H i u.input.σ u.input.r (E.path.mean i) hn
  refine ⟨E.path.clock i,E.path.pos i,hc,fun φ hf => ⟨hf.integral_cont hc,fun t ht => ?_⟩⟩
  have hs := Ioo_subset_Icc_self ht
  have hg := (E.cost i _ hs).full
  have hd := E.frame_deriv (M := u.input.x i) (N := N) hf ht rfl (he t ht)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s h
    exact (E.cost i s h).full.project_mean _ _ _ _ hf.cont
  rw [source,translated,hg.project_x (hu t hs),hg.project_mean _ _ _ _ (hf.spatial_test ..).cont]

end KineticCanards.Circuit
