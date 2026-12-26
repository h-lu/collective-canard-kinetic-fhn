module
public import Solution.TraversalContraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Choice of fixed trial and continuity of the speed at both crossings. -/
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


def fitted (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (Z : ι → Datum) (i : ι) :=
  (Z i).pick P ρ (r i)

structure Solved (l : Filter ι) (P : Physical K b Rm) (A L ρ : ℝ) (R r h : ι → ℝ)
    (Z : ι → Datum) : Prop where
  room : Room P A L ρ
  zoom : Zoom l R r h
  data : ∀ᶠ i in l, Admits Rm L (R i) (r i) (h i) (Z i)

theorem height_fixed {r : ℝ} {Z : Datum} {x : Trial}
    (hr : 0 < r) (hp : 0 < Z.prev) (hx : |x.1| ≤ 1/2) :
    heightUpdate P r (Z.leg P x dR) (Z.leg P x dL) = x.1 ↔
      (Z.leg P x dR).down P r 1 = (Z.leg P x dL).down P r 1 := by
  have he : 0 < P.F (Z.σ,Z.prev) := by
    rw [← P.v_eq]; exact mul_pos hp (P.v_pos _ _)
  have h₁ : (Z.leg P x dL).predicted P r 1 =
      (P.F (Z.σ,Z.prev)^2*(1+x.1)-P.F (Z.σ,0)^2)/r^2 := by
    simp only [Leg.predicted,Leg.atPos,Leg.z,Datum.leg,Datum.endpt,Stage.sign,sub_zero,mul_one,
      sub_self,mul_zero,neg_one_mul,landing_eq P _ _ hx]
  have h₂ : (Z.leg P x dR).predicted P r 1 =
      (P.F (Z.σ,Z.prev)^2-P.F (Z.σ,0)^2)/r^2 := by
    simp [Leg.predicted,Leg.atPos,Leg.z,Datum.leg,Datum.endpt,Stage.sign]
  unfold heightUpdate loss
  rw [h₁,h₂,show ((Z.leg P x dR).σ,(Z.leg P x dR).E) = (Z.σ,Z.prev) from rfl,div_eq_iff (sq_pos_of_pos (div_pos he hr)).ne',div_pow]
  constructor <;> intro h <;> simp only [div_eq_mul_inv] at * <;> linarith

namespace Solved
variable (H : Solved l P A L ρ R r h Z)
include H

theorem chosen : ∀ᶠ i in l, box ρ (fitted P ρ r Z i) ∧
    (Z i).fixed P (r i) (fitted P ρ r Z i) := by
  filter_upwards [contraction H.room H.zoom H.data] with i hi
  have he : ∃ x, box ρ x ∧ (Z i).fixed P (r i) x := hi.fixed H.room.pos
  unfold fitted Datum.pick
  rw [dite_eq_left he]
  exact he.choose_spec

theorem valid : Valid l P A L ρ R r h Z (fitted P ρ r Z) :=
  ⟨H.room,H.zoom,H.data,H.chosen.mono fun _ hi => hi.1⟩

theorem down_match :
    ∀ᶠ i in l, ((Z i).stage P ρ (r i) dR).down P (r i) 1 =
      ((Z i).stage P ρ (r i) dL).down P (r i) 1 := by
  filter_upwards [H.chosen,H.zoom.rp,H.data] with i hi hr hd
  exact (height_fixed hr hd.prev.1.1 (hi.1.1.trans H.room.small)).mp (congrArg Prod.fst hi.2)

theorem up_match :
    ∀ᶠ i in l, (legs P Z (fitted P ρ r Z) uR i).up P (r i) 1 =
      (legs P Z (fitted P ρ r Z) uL i).up P (r i) 1 := by
  have hx := H.valid.up (j := uR) rfl
  have hy := H.valid.up (j := uL) rfl
  filter_upwards [H.chosen,hx,hy,identical_rise H.zoom H.room.large hx,
    identical_rise H.zoom H.room.large hy] with i hi hu hv hp hq
  have hh := bias_fixed (X := legs P Z (fitted P ρ r Z) uR i)
    (Y := legs P Z (fitted P ρ r Z) uL i) rfl hp hq hu.turn_eq hv.turn_eq
  have he : biasUpdate P (r i) (legs P Z (fitted P ρ r Z) uR i)
      (legs P Z (fitted P ρ r Z) uL i) - P.planar (Z i).σ = (fitted P ρ r Z i).2 :=
    congrArg Prod.snd hi.2
  have hg := sub_eq_iff_eq_add'.mp he
  exact hh.mp hg

end Solved
end KineticCanards.Passage
