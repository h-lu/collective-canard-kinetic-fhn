module
public import Solution.TapeWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Physical time envelopes and comparison of the acceleration and speed weights. -/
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


theorem weight_order {R r : ℝ} (H : Scales L R (span r R) (relax L))
    (hr : 0 < r) (hs : s ∈ seg) (j : Stage) :
    j.weight₂ L R r s ≤ (r^2+R)*j.weight₁ R r s := by
  have ht := j.coord_mem hs
  have hp := H.pos
  have hn := H.np
  have he : r^4*(span r R/R) = R*r^2 := by
    field_simp
    linarith [span_mul hr R]
  unfold weight₂ weight₁ size₂ size₁
  split
  · rw [Leg.upLoad,mul_add,← mul_assoc,he]
    linarith [mul_le_mul_of_nonneg_left (H.layer_bounds ht).2 (show 0 ≤ R*r^2 by positivity)]
  rw [Leg.downLoad,mul_add,← mul_assoc,he]
  have hi : 1 ≤ Speed.mass (span r R) (j.coord s) :=
    le_add_of_nonneg_right (mul_nonneg hn.le ht.1)
  linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ r^4 by positivity)]

theorem time_id (R r : ι → ℝ) (p : Zone ι) :
    nominal R r p = slowPace (side p.2.1) (R p.1) (count R r p.1) p.2.2/(r p.1)^2 := by
  simp only [nominal,timeScale,divLine,slowPace,div_eq_mul_inv,mul_inv_rev]
  ring

theorem slow_first {R N : ℝ} (hR : 0 < R) (_hN : 0 < N) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    R ≤ slowPace uR R N t := by
  simp only [slowPace,divisor,rising,↓reduceIte,Stage.root,one_div,div_inv_eq_mul]
  have hm : 1/2 ≤ max (√N)⁻¹ (1-t) := le_trans (by linarith [ht.2]) (le_max_right ..)
  nlinarith

namespace Admissible
variable (H : Admissible l P A L ρ R r h X)
include H

theorem size : primary R r =O[zone l] fun _ => (1:ℝ) := by
  have hr := H.zoom.rb.pow 2
  have hx := H.zoom.bounded.pow 2
  simp only [one_pow] at hr hx
  exact (IsBigO.by_pos (H.heights.mono fun _ h => ⟨(sq_nonneg _).trans h.1,h.2.1⟩)).trans
    ((hr.add hx).comp_tendsto (initial l))

theorem second_size : secondary L R r =O[zone l] primary R r := by
  have hh := H.zoom.rb.pow 2
  simp only [one_pow] at hh
  refine IsBigO.trans (IsBigO.by_pos ?_) (((hh.add H.zoom.bounded).comp_tendsto
    (initial l)).mul_const_order (isBigO_refl ..))
  filter_upwards [(initial l).eventually H.scales,(initial l).eventually H.zoom.rp,
    H.secondary_weight.pos,here l] with p hp hr he ht
  exact ⟨he.le,weight_order hp hr ht _⟩

theorem small_square :
    (fun p => primary R r p*primary R r p) =O[zone l] secondary L R r :=
  IsBigO.by_le (C := 4) (by norm_num) (H.heights.mono fun p hp => by
    rw [← sq,abs_of_nonneg (sq_nonneg _)]; exact hp.2.2)

theorem times :
    ∀ᶠ p in zone l, (R p.1/count R r p.1)/(r p.1)^2 ≤ nominal R r p ∧
      nominal R r p ≤ 2*R p.1/(r p.1)^2 := by
  filter_upwards [(initial l).eventually H.scales,here l] with p hi ht
  rw [time_id]
  have he := slow_bounds (side p.2.1) hi.pos (by linarith [hi.long] : 1 ≤ count R r p.1) ht
  exact ⟨div_le_div_of_nonneg_right he.1 (sq_nonneg _),div_le_div_of_nonneg_right he.2 (sq_nonneg _)⟩

theorem nominal_pos : ∀ᶠ p in zone l, 0 < nominal R r p := by
  filter_upwards [H.times,(initial l).eventually H.zoom.pos,(initial l).eventually H.zoom.np,
    (initial l).eventually H.zoom.rp] with p ht h₁ h₂ h₃
  exact lt_of_lt_of_le (by positivity) ht.1

theorem nominal_load :
    (fun p => nominal R r p*primary R r p) =O[zone l] lift R := by
  apply IsBigO.by_le two_pos.le
  filter_upwards [H.nominal_pos,H.primary_weight.pos,here l,(initial l).eventually H.scales,
    (initial l).eventually H.zoom.rp] with p hp hq ht hs hr
  rw [abs_of_pos (mul_pos hp hq),time_id,primary,weight₁,← mul_assoc,div_mul_cancel₀]
  · exact slow_weight _ hs.pos (by linarith [hs.long]) ht
  exact (sq_pos_of_pos hr).ne'
end Admissible
end KineticCanards.Circuit
