module
public import Solution.ReturnPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One fitted excursion and the clock based at its minimum. -/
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

theorem Timed.follow (H : Timed K b a ε D c μ) (hw : wellPosed K b a ε D)
    (hf : FP K b a ε D (Ici 0) ν) (ht : 0 ≤ t) (he : ν t = μ 0) (hs : s ∈ seg) :
    ν (t+stamp c s) = μ s := by
  have hr := hf.restart (.forward 0) (Ici_subset_Ici.mpr ht)
  rw [add_comm]
  exact H.traverse hw hr (by simpa using he) hs

structure Lap where
  K : ℝ
  b : ℝ
  a : ℝ
  ε : ℝ
  D : ℝ
  c : Stage → ℝ → ℝ
  μ : Stage → ℝ → Law

namespace Lap
variable (Z : Lap)

def time (j : Stage) := total (Z.c j)
def peak := Z.time uL+Z.time uR
def last := Z.peak+Z.time dR
def period := Z.last+Z.time dL
def start : Stage → ℝ
  | uL => 0
  | uR => Z.time uL
  | dR => Z.peak
  | dL => Z.last
def atTime (j : Stage) (s : ℝ) := Z.start j+stamp (Z.c j) s

def cycle : Cycle :=
  ⟨Z.D,Z.period,Z.peak,circuit Z.K Z.b Z.a Z.ε Z.D Z.period (Z.μ uL 0)⟩

structure Valid : Prop where
  well : wellPosed Z.K Z.b Z.a Z.ε Z.D
  pieces : ∀ j, Timed Z.K Z.b Z.a Z.ε Z.D (Z.c j) (Z.μ j)
  up : Z.μ uL 1 = Z.μ uR 0
  down : Z.μ dR 1 = Z.μ dL 0
  low : Z.μ dL 1 = Z.μ uL 0

structure Closed : Prop extends Z.Valid where
  high : Z.μ uR 1 = Z.μ dR 0

@[simp] theorem at_zero (j : Stage) : Z.atTime j 0 = Z.start j := by simp [atTime]
@[simp] theorem at_one (j : Stage) : Z.atTime j 1 = Z.start j + Z.time j := by simp [atTime,time]

variable {Z}
namespace Valid
variable (H : Z.Valid)
include H

theorem timer (j : Stage) : Timer (Z.c j) := (H.pieces j).timer
theorem time_pos (j : Stage) : 0 < Z.time j := (H.timer j).positive
theorem peak_pos : 0 < Z.peak := add_pos (H.time_pos uL) (H.time_pos uR)
theorem last_pos : 0 < Z.last := add_pos H.peak_pos (H.time_pos dR)
theorem period_pos : 0 < Z.period := add_pos H.last_pos (H.time_pos dL)

theorem split : Z.peak ∈ Ioo 0 Z.period :=
  ⟨H.peak_pos,(lt_add_of_pos_right _ (H.time_pos dR)).trans (lt_add_of_pos_right _ (H.time_pos dL))⟩

theorem reach : Reaches Z.K Z.b Z.a Z.ε Z.D (Z.μ dR 0) (Z.μ uR 1) := by
  have h (j : Stage) := (H.pieces j).reach H.well
  have h₁ := h dR
  have h₂ := h dL
  have h₃ := h uL
  rw [H.down] at h₁
  rw [H.low] at h₂
  rw [H.up] at h₃
  exact ((h₁.trans H.well h₂).trans H.well h₃).trans H.well (h uR)

theorem strict (j : Stage) : StrictMonoOn (Z.atTime j) seg :=
  fun _ hs _ ht h => add_lt_add_right ((H.timer j).strict hs ht h) _

theorem cover {j : Stage} (ht : t ∈ Icc (Z.start j) (Z.start j+Z.time j)) :
    ∃ s ∈ seg, Z.atTime j s = t := by
  apply intermediate_value_Icc zero_le_one
    ((continuous_const.add (H.timer j).continuous).continuousOn (s := seg))
  change t ∈ Icc (Z.atTime j 0) (Z.atTime j 1)
  simpa using ht

theorem up_cover (ht : t ∈ Icc 0 Z.peak) :
    ∃ j, j.rising = true ∧ ∃ s ∈ seg, Z.atTime j s = t := by
  rcases le_total t (Z.time uL) with h|h
  · exact ⟨uL,rfl,H.cover ⟨ht.1,by simpa [start] using h⟩⟩
  exact ⟨uR,rfl,H.cover ⟨h,ht.2⟩⟩

theorem down_cover (ht : t ∈ Icc Z.peak Z.period) :
    ∃ j, j.rising = false ∧ ∃ s ∈ seg, Z.atTime j s = t := by
  rcases le_total t Z.last with h|h
  · exact ⟨dR,rfl,H.cover ⟨ht.1,h⟩⟩
  exact ⟨dL,rfl,H.cover ⟨h,ht.2⟩⟩

theorem all_cover (ht : t ∈ Icc 0 Z.period) : ∃ j, ∃ s ∈ seg, Z.atTime j s = t := by
  rcases le_total t Z.peak with h|h
  · obtain ⟨j,_,hh⟩ := H.up_cover ⟨ht.1,h⟩
    exact ⟨j,hh⟩
  obtain ⟨j,_,hh⟩ := H.down_cover ⟨h,ht.2⟩
  exact ⟨j,hh⟩

end Valid
end Lap
end KineticCanards.Circuit
