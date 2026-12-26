module
public import Solution.ExcursionData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix a cell and a small recovery rate. The original diffusivity
is chosen by the scalar equation at each admissible radius. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Branch
variable {K b Rm a ε D E R S c C d M η : ℝ}

def left (c : ℝ) := c/2/6
def right (C : ℝ) := 2*(2*C)

theorem left_pos (hc : 0 < c) : 0 < left c := by unfold left; positivity
theorem right_pos (hc : 0 < C) : 0 < right C := by unfold right; positivity

def Lower (K b c : ℝ) := min 1 (min (lower K b) (lo K b (left c)*floorRatio K b))
def Upper (K b C L : ℝ) := max (2*C) (max (upper K b)
  (max (hi K b (right C)*ceilRatio K b) (C+2*L*upper K b)))

theorem lower_bound_pos (hb : 0 < b) (hp : 0 < β K b) (hc : 0 < c) : 0 < Lower K b c :=
  lt_min zero_lt_one (lt_min (lower_pos hb hp)
    (mul_pos (lo_pos hp (left_pos hc)) (floorRatio_pos hb hp)))

theorem upper_bound_pos (K b L : ℝ) (hC : 0 < C) : 0 < Upper K b C L :=
  (by positivity : 0 < 2*C).trans_le (le_max_left _ _)

structure Slice (K b a ε d Rm c C M L : ℝ) (B : Model) : Prop where
  coupling : 128 ≤ K
  parameter : 1/2-1/K < b ∧ b < 1/2
  rightEnd : 1 < Rm ∧ Rm < 2
  small : ε ∈ Ioc 0 1
  log : 1 ≤ |Real.log ε|
  scale : 1 ≤ M
  low : 0 < c
  high : 0 < C
  lip : 0 < L
  window : Tilt.Window K b d Rm
  star : Tilt.inverse K b d a ∈ Icc 0 d
  exactCell : Tilt.offset K b (Tilt.inverse K b d a) = a
  scalar : ∀ R ∈ band M Rm ε, Scalar K b a ε d C (fun D => B.drift D R)
  excursions : Excursions K b d Rm ε c C B
  room : ∀ R ∈ band M Rm ε, History.room c C ε R
  landing : ∀ D ∈ Icc 0 d, ∀ E ∈ Icc 0 d, ∀ R ∈ Ioc 0 Rm,
    |Tilt.landing K D R - Tilt.landing K E R| ≤ L * |D-E|
  threshold : 4*hi K b (right C)*ε*(L*d + C*√d) ≤ 1/4

variable {B : Model} {L : ℝ}

namespace Slice
variable (H : Slice K b a ε d Rm c C M L B)
include H

theorem beta : 0 < β K b := beta_pos H.coupling H.parameter.1

theorem recovery : 0 < b := b_pos H.coupling H.parameter.1

theorem in_broad (hr : R ∈ band M Rm ε) : R ∈ broad Rm ε := band_sub H.scale H.small.1 hr

theorem in_radius (hr : R ∈ band M Rm ε) : R ∈ Ioc 0 Rm :=
  ⟨broad_pos H.small.1 (H.in_broad hr),hr.2⟩

theorem in_slab (hr : R ∈ band M Rm ε) : B.diff K b a ε d R ∈ slab K b d ε :=
  (H.scalar R hr).spec.1

theorem in_diff (hr : R ∈ band M Rm ε) : B.diff K b a ε d R ∈ Ioc 0 d :=
  (H.scalar R hr).domain (H.in_slab hr)

theorem location (hr : R ∈ band M Rm ε) :
    Located K b ε (B.diff K b a ε d R) (Tilt.inverse K b d a) :=
  (H.scalar R hr).location H.star H.exactCell

theorem shape (hr : R ∈ band M Rm ε) : Shape K b d ε (B.diff K b a ε d R) R B :=
  H.excursions.shape _ (H.in_slab hr) _ (H.in_broad hr)

theorem fit_cell (hr : R ∈ band M Rm ε) :
    B.cell K b ε (B.diff K b a ε d R) R = a := by
  have hh : fit K b a ε (fun D => B.drift D R) (B.diff K b a ε d R) = 0 :=
    (H.scalar R hr).spec.2
  unfold fit at hh
  unfold Model.cell
  linarith

theorem charts (hr : R ∈ band M Rm ε) (hd : D ∈ slab K b d ε) :
    Nonempty (History.Chart K b (B.cell K b ε D R) ε D R (c/2) (2*C) (B.drift D) (B.peak D R)) := by
  obtain ⟨P⟩ := H.excursions.history D hd R (H.in_broad hr)
  exact History.local_chart P (H.in_radius hr).1 ((H.scalar R hr).domain hd).1 H.low H.high (H.room R hr)

theorem at_fixed (hr : R ∈ band M Rm ε) (hs : S ∈ band M Rm ε) (hrs : R ≤ S)
    (hd : D ∈ slab K b d ε) :
    Descends (B.drift D) (left c) (right C) D R S := by
  apply Descends.global (J := band M Rm ε) (by unfold band; infer_instance) _ hr hs hrs
  intro r h
  obtain ⟨P⟩ := H.charts h hd
  have hc := H.low
  have hC := H.high
  exact (P.local_order (H.in_radius h).1 ((H.scalar r h).domain hd).1
    (by positivity) (by positivity)).mono fun _ h _ => h

theorem width (hr : R ∈ band M Rm ε) (hs : S ∈ band M Rm ε) (hrs : R < S) :
    Width K b (left c) (right C) ε R S (B.diff K b a ε d R) (B.diff K b a ε d S) :=
  Branch.width (H.scalar _ hr) (H.scalar _ hs) (left_pos H.low) (H.in_radius hr).1 hrs
    (fun _ hd => H.at_fixed hr hs hrs.le hd)

end Slice
end KineticCanards.Branch
