module
public import Solution.TraversalData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Transport of the trial and data estimates to all four pieces of a single excursion. -/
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

open Stage
variable {Z W : ι → Datum} {x y : ι → Trial}

structure Change (l : Filter ι) (L : ℝ) (R r d q : ι → ℝ) (Z W : ι → Datum) : Prop where
  nn : ∀ᶠ i in l, 0 ≤ d i
  force : ∀ᶠ i in l, 0 ≤ q i
  order : q =O[l] d
  noise : (fun i => (Z i).σ-(W i).σ) =O[l] d
  prev : (fun i => (Z i).prev-(W i).prev) =O[l] fun i => R i*d i
  next : (fun i => (Z i).next-(W i).next) =O[l] fun i => R i*d i
  drive : ∀ j : Stage, (fun p => (Z p.1).J j p.2-(W p.1).J j p.2) =O[line l]
    fun p => j.load L (R p.1) (count R r p.1) p.2*q p.1

structure Coupled (l : Filter ι) (P : Physical K b Rm) (A L ρ : ℝ) (R r h d q : ι → ℝ)
    (Z W : ι → Datum) (x y : ι → Trial) : Prop extends Change l L R r d q Z W where
  first : Valid l P A L ρ R r h Z x
  second : Valid l P A L ρ R r h W y
  width : (fun i => (x i).1-(y i).1) =O[l] d
  offset : (fun i => (x i).2-(y i).2) =O[l] d

theorem span_ratio {A R X Y r : ℝ} (hA : 2 ≤ A) (hL : A^4 ≤ L) (hr : 0 < r)
    (hp : 0 < X) (hx : X ≤ A*R) (hy : R/A ≤ Y) : span r X ≤ L*span r Y := by
  have ha : 0 < A := by linarith
  have he := (div_le_iff₀ ha).mp hy
  have hf : X ≤ A^2*Y := by linarith only [hx,mul_le_mul_of_nonneg_left he ha.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hL (sq_nonneg (Y/r)))
  unfold span
  rw [show A^4 = (A^2)^2 by ring,← mul_pow,← mul_div_assoc]
  exact pow_le_pow_left₀ (div_pos hp hr).le (div_le_div_of_nonneg_right hf hr.le) _

namespace Coupled
variable (H : Coupled l P A L ρ R r h d q Z W x y)
include H

theorem σ : Twin l d (fun i => (Z i).σ) (fun i => (W i).σ) (fun _ => 1) :=
  Twin.one H.first.noise H.second.noise H.noise

theorem peak : Twin l d (fun i => (Z i).prev) (fun i => (W i).prev) R :=
  ⟨H.first.prev,H.second.prev,H.prev⟩

theorem trough : Twin l d (fun i => landing P (Z i).σ (Z i).prev (x i).1)
    (fun i => landing P (W i).σ (W i).prev (y i).1) R := by
  have hh := Twin.one H.first.trial₁ H.second.trial₁ H.width
  have hz := ((H.σ.pair (H.peak.trans H.first.zoom.bounded)).pair hh).smooth (ratio_smooth P)
  exact (H.peak.mul_bdd hz).congr (Eventually.of_forall fun _ => ratio_eq P _ _ _)
    (Eventually.of_forall fun _ => ratio_eq P _ _ _)

theorem endpt (j : Stage) :
    Twin l d (fun i => (Z i).endpt P (x i) j) (fun i => (W i).endpt P (y i) j) R := by
  cases j with
  | dR => exact H.peak
  | uR => exact ⟨H.first.next,H.second.next,H.next⟩
  | uL | dL => exact H.trough

theorem common (j : Stage) :
    Common l P L R r h d (legs P Z x j) (legs P W y j) :=
  ⟨H.first.zoom,H.first.room.large,H.first.range j,H.second.range j,H.nn,H.σ,H.endpt j,
    Eventually.of_forall fun _ => rfl,(H.σ.smooth P.planar_smooth).add
      (Twin.one H.first.trial₂ H.second.trial₂ H.offset)⟩

theorem rising {j : Stage} (hj : j.rising = true) :
    Rising l P L R r h d q (legs P Z x j) (legs P W y j) := by
  refine ⟨H.common j,H.first.up hj,H.second.up hj,?_⟩
  simpa only [Stage.load,hj,↓reduceIte] using! H.drive j

theorem falling {j : Stage} (hj : j.rising = false) :
    Falling l P L R r h d q (legs P Z x j) (legs P W y j) := by
  refine ⟨H.common j,H.first.down hj,H.second.down hj,?_,?_⟩
  · have hr := H.first.room
    filter_upwards [H.first.endpoint j,H.second.endpoint j,H.first.zoom.rp] with i hx hy hp
    exact ⟨span_ratio hr.wide hr.high hp hx.1.1 hx.2.1.2 hy.2.1.1,
      span_ratio hr.wide hr.high hp hy.1.1 hy.2.1.2 hx.2.1.1⟩
  simpa only [Stage.load,hj,Bool.false_eq_true,↓reduceIte] using! H.drive j

theorem step (hw : d =O[l] w) (hn : ∀ᶠ i in l, 0 ≤ w i)
    (hq : q =O[l] fun i => h i*w i) :
    Twin l w (fun i => (Z i).step P (r i) (x i)) (fun i => (W i).step P (r i) (y i)) h := by
  have hh := (H.falling (j := dR) rfl).update (H.falling (j := dL) rfl)
    H.force H.order hw hq
  have hu := bias_change (H.rising (j := uR) rfl) (H.rising (j := uL) rfl)
    (Eventually.of_forall fun _ => ⟨rfl,rfl⟩)
    (Eventually.of_forall fun _ => ⟨rfl,rfl,rfl,rfl⟩) H.order hw hq hn
  exact hh.pair hu

end Coupled
end KineticCanards.Passage
