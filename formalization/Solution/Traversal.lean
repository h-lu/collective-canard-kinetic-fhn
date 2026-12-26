module
public import Solution.LandingRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! One excursion indexed in physical order. Each position variable still runs from a turn to the fold. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)

variable {K b Rm L A s a : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {X Y : ι → Leg}

variable {ρ : ℝ}

inductive Stage | dR | dL | uL | uR deriving DecidableEq

instance : Fintype Stage where
  elems := {.dR,.dL,.uL,.uR}
  complete := by intro j; cases j <;> simp

namespace Stage

def sign : Stage → ℝ
  | dR | uR => 1
  | dL | uL => -1

def rising : Stage → Bool
  | dR | dL => false
  | uL | uR => true

def load (j : Stage) (L R N t : ℝ) :=
  if j.rising then Leg.upLoad L R N t else Leg.downLoad R N t

theorem abs_sign (j : Stage) : |j.sign| = 1 := by cases j <;> norm_num [sign]

end Stage

open Stage
abbrev Trial := ℝ × ℝ
def box (ρ : ℝ) (x : Trial) := |x.1| ≤ ρ ∧ |x.2| ≤ ρ
theorem box_iff {x : Trial} : box ρ x ↔ ‖x‖ ≤ ρ := by rw [Prod.norm_def,max_le_iff]; rfl

structure Datum where
  σ : ℝ
  prev : ℝ
  next : ℝ
  J : Stage → ℝ → ℝ

def Within (Rm R u : ℝ) := u ∈ Ioc 0 Rm ∧ u ∈ Icc (R/2) (2*R)
structure Admits (Rm L R r h : ℝ) (X : Datum) : Prop where
  small : |X.σ| ≤ h
  prev : Within Rm R X.prev
  next : Within Rm R X.next
  cont : ∀ j, ContinuousOn (X.J j) seg
  force : ∀ j, ∀ t ∈ seg, |X.J j t| ≤ h*j.load L R (span r R) t

namespace Datum

def endpt (P : Physical K b Rm) (X : Datum) (x : Trial) : Stage → ℝ
  | dR => X.prev
  | uR => X.next
  | dL | uL => landing P X.σ X.prev x.1

def leg (P : Physical K b Rm) (X : Datum) (x : Trial) (j : Stage) : Leg :=
  ⟨X.σ,X.endpt P x j,j.sign,P.planar X.σ+x.2,X.J j⟩

def step (P : Physical K b Rm) (r : ℝ) (X : Datum) (x : Trial) : Trial :=
  (heightUpdate P r (X.leg P x dR) (X.leg P x dL),
    biasUpdate P r (X.leg P x uR) (X.leg P x uL)-P.planar X.σ)

def fixed (P : Physical K b Rm) (r : ℝ) (X : Datum) (x : Trial) :=
  X.step P r x = x

def pick (P : Physical K b Rm) (ρ r : ℝ) (X : Datum) : Trial := by
  classical
  exact if he : ∃ x, box ρ x ∧ X.fixed P r x then he.choose else 0

def stage (P : Physical K b Rm) (ρ r : ℝ) (X : Datum) := X.leg P (X.pick P ρ r)

end Datum

variable {Z : Datum} {x : Trial} {R₀ r₀ h₀ : ℝ}
namespace Room
variable (S : Room P A L ρ) (H : Admits Rm L R₀ r₀ h₀ Z)
  (hh : h₀ ≤ ρ) (hx : box ρ x)
include S H hh hx

theorem endpt (j : Stage) :
    Z.endpt P x j ∈ Ioc 0 2 ∧ Z.endpt P x j ∈ Icc (R₀/A) (A*R₀) ∧
    j.sign*Z.endpt P x j ∈ Icc (-1:ℝ) Rm := by
  have hA := S.wide
  have hA' : 0 < A := by linarith
  have hp := P.radius
  have hR : 0 < R₀ := by linarith [H.prev.1.1,H.prev.2.2]
  have hr (z : ℝ) (hz : Within Rm R₀ z) :
      z ∈ Ioc 0 2 ∧ z ∈ Icc (R₀/A) (A*R₀) ∧ 1*z ∈ Icc (-1:ℝ) Rm := by
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hz
    refine ⟨⟨h₁,h₂.trans hp.2.le⟩,⟨(div_le_iff₀ hA').mpr ?_,?_⟩,?_⟩
    · nlinarith
    · nlinarith
    · rw [one_mul]; exact ⟨by linarith,h₂⟩
  have hv : Z.σ ∈ Icc (-ρ) ρ := abs_le.mp (H.small.trans hh)
  have ht : x.1 ∈ Icc (-ρ) ρ := abs_le.mp hx.1
  have hz := Ioc_subset_Icc_self H.prev.1
  have hi := S.left _ hv _ hz _ ht
  have hs := S.size _ hv _ hz _ ht
  have he := landing_pos P Z.σ x.1 H.prev.1.1
  have hl : landing P Z.σ Z.prev x.1 ∈ Icc (R₀/A) (A*R₀) := by
    rw [← ratio_eq]
    obtain ⟨hu,hv⟩ := H.prev.2
    have hm := mul_le_mul hu hs.1 (by positivity) H.prev.1.1.le
    have hn := mul_le_mul hv hs.2 (ratio_pos P _).le (by positivity)
    exact ⟨le_trans (le_of_eq (by field_simp)) hm,hn.trans_eq (by ring)⟩
  cases j with
  | dR => exact hr _ H.prev
  | uR => exact hr _ H.next
  | dL | uL =>
    exact ⟨⟨he,hi.le.trans (by norm_num)⟩,hl,
      show -1 ≤ -1*landing P Z.σ Z.prev x.1 ∧ -1*landing P Z.σ Z.prev x.1 ≤ Rm from
        ⟨by linarith,by linarith [hp.1]⟩⟩

end Room
end KineticCanards.Passage
