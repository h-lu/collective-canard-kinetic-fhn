module
public import Solution.PassageCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The physical coefficients satisfy the uniform comparison hypotheses of the rising equation. -/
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

def pulse (L : ℝ) (R r : ι → ℝ) (p : ι × ℝ) :=
  Speed.source (relax L) (count R r p.1) (R p.1) p.2

namespace Rising
variable (H : Rising l P L R r h d q X Y)
include H

theorem weight_pos : ∀ᶠ p in line l, 0 < upWeight L R r p := by
  exact across_iff.mpr (H.first.mono fun _ hi _ ht =>
    add_pos zero_lt_one (mul_pos (div_pos hi.np hi.pos) (hi.scales.layer_bounds ht).1))

theorem pulse_eq : ∀ᶠ p in line l, R p.1*upWeight L R r p = pulse L R r p := by
  filter_upwards [(line_fst l).eventually H.zoom.pos] with p hp
  unfold upWeight Leg.upLoad pulse Speed.source
  rw [mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ hp.ne',add_comm]

theorem pulse_ge : ∀ᶠ p in line l, R p.1 ≤ pulse L R r p := by
  exact across_iff.mpr (H.first.mono fun _ hi _ ht =>
    le_add_of_nonneg_left (mul_pos hi.np (hi.scales.layer_bounds ht).1).le)

theorem pulse_pos : ∀ᶠ p in line l, 0 < pulse L R r p :=
  (((line_fst l).eventually H.zoom.pos).and H.pulse_ge).mono fun _ hi => hi.1.trans_le hi.2

theorem J₁ : atLine X Leg.J =O[line l] fun p => h p.1*upWeight L R r p :=
  IsBigO.by_abs (across_iff.mpr (H.up₁.mono fun _ hi _ ht => hi.force _ ht))

theorem J₂ : atLine Y Leg.J =O[line l] fun p => h p.1*upWeight L R r p :=
  IsBigO.by_abs (across_iff.mpr (H.up₂.mono fun _ hi _ ht => hi.force _ ht))

theorem drive (hq : q =O[l] d) :
    (fun p => atLine X Leg.drive p-atLine Y Leg.drive p) =O[line l]
      fun p => pulse L R r p*d p.1 := by
  have hh := H.zoom.hb.comp_tendsto (line_fst l)
  have hu : axes R =O[line l] pulse L R r :=
    IsBigO.by_pos (((line_fst l).eventually H.zoom.nonneg).and H.pulse_ge)
  apply H.input_change H.J₁ H.input (hu.mul (isBigO_refl (axes d) _))
  · refine (((isBigO_refl (pulse L R r) _).mul (isBigO_refl (axes d) _)).right_order
      hh).congr' ?_ .rfl
    filter_upwards [H.pulse_eq] with p hp
    rw [← hp]
    unfold axes
    simp only [Function.comp_apply]
    ring
  refine ((isBigO_refl (pulse L R r) _).mul (hq.comp_tendsto (line_fst l))).congr' ?_ .rfl
  filter_upwards [H.pulse_eq] with p hp
  rw [← hp,mul_assoc]
  rfl

theorem near (hq : q =O[l] d) :
    ∃ C > 0, ∀ᶠ i in l, ∀ (u : Leg.Up P L (R i) (r i) (h i) (X i))
      (v : Leg.Up P L (R i) (r i) (h i) (Y i)), u.equation.Nearby v.equation (C*d i) := by
  have hd := H.step
  have hp := H.zoom.nonneg
  have hh : ∀ᶠ p in line l, 0 ≤ axes d p := (line_fst l).eventually hd
  have hv := (((line_fst l).eventually hp).and hh).mono fun _ hi => mul_nonneg hi.1 hi.2
  obtain ⟨A,ha,h₁⟩ := H.stiff_scale.diff.positive_bound
    ((H.pos_drag.and hh).mono fun _ hi => mul_nonneg hi.1 hi.2)
  obtain ⟨B,hb,h₂⟩ := H.target.gap.positive_bound hh
  obtain ⟨C,hc,h₃⟩ := H.slope.diff.positive_bound hv
  obtain ⟨D,hd',h₄⟩ := (H.drive hq).positive_bound
    ((H.pulse_pos.and hh).mono fun _ hi => mul_nonneg hi.1.le hi.2)
  obtain ⟨E,he,h₅⟩ := H.lin.diff.positive_bound hv
  have hl := H.lp
  let T := A+B+C+D+3*L*E
  have ht : 0 < T := by unfold T; positivity
  refine ⟨T/L,by positivity,?_⟩
  filter_upwards [across_iff.mp h₁,across_iff.mp h₂,across_iff.mp h₃,across_iff.mp h₄,
    across_iff.mp h₅,hd,hp,across_iff.mp H.pulse_ge,across_iff.mp H.pos_drag]
    with i hA hB hC hD hE hi hr hu hx
  intro u v
  have hs : L*(T/L*d i) = T*d i := by field_simp
  refine ⟨by positivity,fun t h => ?_,fun t h => ?_,fun t h => ?_,fun t h z hz => ?_⟩
  · rw [hs]
    exact (hA t h).trans (by
      change A*(dragLine R r (i,t)*d i) ≤ T*d i*dragLine R r (i,t)
      have ht' : A ≤ T := by unfold T; linarith [mul_pos hl he]
      linarith only [mul_le_mul_of_nonneg_right ht' (mul_nonneg (hx _ h) hi)])
  · rw [hs]
    exact (hB t h).trans (mul_le_mul_of_nonneg_right (by unfold T; linarith [mul_pos hl he]) hi)
  · rw [hs]
    exact (hC t h).trans (by
      change C*(R i*d i) ≤ _
      linarith only [mul_le_mul_of_nonneg_right (show C ≤ T by unfold T; linarith [mul_pos hl he])
        (mul_nonneg hr hi)])
  · rw [add_sub_add_comm,← sub_mul,hs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hz.1]
    have hg := mul_le_mul (hE t h) hz.2 hz.1
      (show 0 ≤ E*(R i*d i) by positivity)
    refine (add_le_add (hD t h) hg).trans ?_
    change D*(pulse L R r (i,t)*d i)+E*(R i*d i)*(3*L) ≤ T*d i*pulse L R r (i,t)
    have ht' : D+3*L*E ≤ T := by unfold T; linarith
    have hm : R i ≤ pulse L R r (i,t) := hu t h
    linarith only [mul_le_mul_of_nonneg_right ht' (mul_nonneg hi (hr.trans hm)),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ L*E*d i by positivity)]

end Rising
end KineticCanards.Passage
