module
public import Solution.Traversal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Passage from an admissible excursion and a trial to the four admissible velocity problems. -/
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

def legs (P : Physical K b Rm) (Z : ι → Datum) (x : ι → Trial) (j : Stage) (i : ι) :=
  (Z i).leg P (x i) j

structure Valid (l : Filter ι) (P : Physical K b Rm) (A L ρ : ℝ) (R r h : ι → ℝ)
    (Z : ι → Datum) (x : ι → Trial) : Prop where
  room : Room P A L ρ
  zoom : Zoom l R r h
  data : ∀ᶠ i in l, Admits Rm L (R i) (r i) (h i) (Z i)
  trial : ∀ᶠ i in l, box ρ (x i)

namespace Valid
variable (H : Valid l P A L ρ R r h Z x)
include H

theorem σ_limit : Tendsto (fun i => (Z i).σ) l (𝓝 0) :=
  (IsBigO.by_abs (H.data.mono fun _ hi => hi.small)).trans_tendsto H.zoom.limit

theorem noise : (fun i => (Z i).σ) =O[l] fun _ => (1:ℝ) :=
  (IsBigO.by_abs (H.data.mono fun _ hi => hi.small)).trans H.zoom.hb

theorem small : ∀ᶠ i in l, h i ≤ ρ := H.zoom.limit.eventually (ge_mem_nhds H.room.pos)

theorem prev : (fun i => (Z i).prev) =O[l] R :=
  IsBigO.by_le (C := 2) two_pos.le (H.data.mono fun _ hi =>
    (abs_of_pos hi.prev.1.1).trans_le hi.prev.2.2)

theorem next : (fun i => (Z i).next) =O[l] R :=
  IsBigO.by_le (C := 2) two_pos.le (H.data.mono fun _ hi =>
    (abs_of_pos hi.next.1.1).trans_le hi.next.2.2)

theorem trial₁ : (fun i => (x i).1) =O[l] fun _ => (1:ℝ) :=
  IsBigO.by_const (C := ρ) (H.trial.mono fun _ hi => hi.1)

theorem trial₂ : (fun i => (x i).2) =O[l] fun _ => (1:ℝ) :=
  IsBigO.by_const (C := ρ) (H.trial.mono fun _ hi => hi.2)

theorem endpoint (j : Stage) : ∀ᶠ i in l, (legs P Z x j i).E ∈ Ioc 0 2 ∧
    (legs P Z x j i).E ∈ Icc (R i/A) (A*R i) ∧
    j.sign*(legs P Z x j i).E ∈ Icc (-1:ℝ) Rm := by
  filter_upwards [H.data,H.small,H.trial] with i hd hh hx
  exact H.room.endpt hd hh hx j

theorem bias : ∀ᶠ i in l, P.planar (Z i).σ+(x i).2 ∈
    Icc (Branch.center b/2) (2*Branch.center b) := by
  filter_upwards [H.data,H.small,H.trial] with i hd hh hx
  exact H.room.bias _ (abs_le.mp (hd.small.trans hh)) _ (abs_le.mp hx.2)

theorem range (j : Stage) :
    ∀ᶠ i in l, Leg.Range P L (R i) (r i) (h i) (legs P Z x j i) := by
  have hc := Branch.center_pos P.bp
  have hb : 2*Branch.center b ≤ 1 := by unfold Branch.center; linarith [P.coupling.2]
  filter_upwards [H.zoom.range_ready (P := P) H.room.large,H.data,H.bias,H.endpoint j,
    H.σ_limit.eventually H.room.profile,H.zoom.pos] with i hi hd he ht hs hr
  refine hi _ _ _ _ _ j.abs_sign ((abs_of_pos ((half_pos hc).trans_le he.1)).trans_le
    (he.2.trans hb)) ?_ ht.1.2 (hd.cont j)
  intro t hu
  have hp : (legs P Z x j i).E/R i ∈ Icc (1/A) A := by
    rw [mem_Icc,le_div_iff₀ hr,div_le_iff₀ hr,one_div,inv_mul_eq_div]
    exact ht.2.1
  apply hs _ hp
  have hh := P.radius.1
  have hy := ht.2.2
  change j.sign*(Z i).endpt P (x i) j ∈ Icc (-1:ℝ) Rm at hy
  have hx := sub_nonneg.mpr hu.2
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_right hy.1 hx,hu.1],
    by nlinarith only [mul_le_mul_of_nonneg_right hy.2 hx,
      mul_nonneg (show 0 ≤ Rm by linarith) hu.1]⟩

theorem up {j : Stage} (hj : j.rising = true) :
    ∀ᶠ i in l, Leg.Up P L (R i) (r i) (h i) (legs P Z x j i) := by
  filter_upwards [H.range j,H.data] with i hi he
  exact ⟨hi,fun t ht => by simpa only [Stage.load,hj,↓reduceIte] using! he.force j t ht⟩

theorem down {j : Stage} (hj : j.rising = false) :
    ∀ᶠ i in l, Leg.Down P L (R i) (r i) (h i) (legs P Z x j i) := by
  filter_upwards [H.range j,H.data] with i hi he
  refine ⟨hi,fun t ht => ?_⟩
  simpa only [Stage.load,hj,Bool.false_eq_true,↓reduceIte] using! he.force j t ht

end Valid
end KineticCanards.Passage
