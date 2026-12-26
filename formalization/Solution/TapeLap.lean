module
public import Solution.LapOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Physical excursions of an arbitrary prescribed history. A constant history closes exactly. -/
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
variable {R r h d q w : ι → ℝ} {j : Stage} {n : ℕ}

variable {X Y : ι → Tape}

variable {U V : ι → Peaks} {J I : ι → Drive}

def Tape.lap (Z : Tape) (P : Physical K b Rm) (ρ r : ℝ) (n : ℕ) : Lap :=
  ⟨K,b,Z.cell P ρ r n,r^2,Z.σ^2,fun j => Z.pace P ρ r (idx j n),
    fun j => Z.laws P ρ r (idx j n)⟩

def Peaks.current (U : Peaks) (P : Physical K b Rm) (ρ r : ℝ) :=
  (U.run P ρ r).lap P ρ r 0

def Peaks.topLaw (U : Peaks) (P : Physical K b Rm) (ρ r : ℝ) :=
  (U.current P ρ r).μ uR 1

def repeatPeak (σ R : ℝ) : Peaks := ⟨σ,fun _ => R⟩

theorem Consistent.laps (H : Consistent l P A L ρ R r h X) :
    ∀ᶠ i in l, ∀ n, ((X i).lap P ρ (r i) n).Valid := by
  filter_upwards [H.glued_laws,H.timed_laws,H.zoom.rnn,H.zoom.le,H.zoom.hsmall]
    with i hg ht hn hl hs
  intro n
  obtain ⟨h₁,h₂,h₃,_⟩ := glued_iff.mp hg n
  refine ⟨kinetic_well_posed P.strong P.bp.le _
    ⟨sq_nonneg _,pow_le_one₀ hn (hl.trans hs)⟩ (sq_nonneg _),?_,h₁,h₃,h₂⟩
  intro j
  have hh := ht (idx j n)
  rw [idx_div] at hh
  exact hh

namespace Given
variable (H : Given l P A L ρ R r h U)
include H

theorem before :
    ∀ᶠ i in l, ((U i).drop 1).topLaw P ρ (r i) = ((U i).current P ρ (r i)).μ dR 0 := by
  filter_upwards [H.drop_laws fun _ => 1,H.admissible.glued_laws] with i hd hg
  exact (hd (idx uR 0) 1 (by simp)).trans (glued_iff.mp hg 0).2.2.2

theorem reach :
    ∀ᶠ i in l, Reaches K b ((run P ρ r U i).cell P ρ (r i) 0) (r i^2) ((U i).σ^2)
      (((U i).drop 1).topLaw P ρ (r i)) ((U i).topLaw P ρ (r i)) := by
  filter_upwards [H.before,H.consistent.laps] with i he hl
  rw [he]
  exact (hl 0).reach

theorem closed (he : ∀ᶠ i in l, (U i).drop 1 = U i) :
    ∀ᶠ i in l, ((U i).current P ρ (r i)).Closed := by
  filter_upwards [he,H.before,H.consistent.laps] with i hi hb hl
  rw [hi] at hb
  exact ⟨hl 0,hb⟩

end Given
end KineticCanards.Circuit
