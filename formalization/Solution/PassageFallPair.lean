module
public import Solution.PassageFallScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform comparison of descending coefficients. The small force tolerance only enters the equal-height error. -/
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

namespace Falling
variable (H : Falling l P L R r h d q X Y)
include H

theorem compare (hq : ∀ᶠ i in l, 0 ≤ q i) :
    ∃ C > 0, ∀ᶠ i in l, ∃ (u : Leg.Down P L (R i) (r i) (h i) (X i))
      (v : Leg.Down P L (R i) (r i) (h i) (Y i)),
      u.equation.Nearby v.equation (C*d i) (C*shift h d q i) := by
  have hd : ∀ᶠ p in line l, 0 ≤ axes d p := (line_fst l).eventually H.step
  have hn : ∀ᶠ p in line l, 0 ≤ axes (countAt r X) p :=
    (line_fst l).eventually (H.down₁.mono fun _ hi => hi.npos.le)
  have hp := (hn.and hd).mono fun _ hi => mul_nonneg hi.1 hi.2
  have h₀ : ∀ᶠ p in line l, 0 ≤ shift h d q p.1*costAt r X p := by
    exact across_iff.mpr ((H.down₁.and (H.shift_nn hq)).mono fun _ hi _ ht =>
      mul_nonneg hi.2 (mul_nonneg hi.1.npos.le (Speed.mass_pos hi.1.npos ht.1).le))
  have hh := H.stiff_order.trans (H.nle.comp_tendsto (line_fst l))
  obtain ⟨A,ha,h₁⟩ := (hh.mul_bdd H.target).diff.positive_bound hp
  obtain ⟨B,hb,h₂⟩ := hh.diff.positive_bound hp
  obtain ⟨C,hc,h₃⟩ := (H.drive hq).positive_bound h₀
  obtain ⟨D,hD,h₄⟩ := (H.lin.neg.trans (H.zoom.bounded.comp_tendsto (line_fst l))).gap.positive_bound hd
  let T := A+B+C+D
  have ht : 0 < T := by unfold T; positivity
  have hl := H.lp
  refine ⟨T/L,by positivity,?_⟩
  filter_upwards [across_iff.mp h₁,across_iff.mp h₂,across_iff.mp h₃,across_iff.mp h₄,H.step,
    H.down₁,H.down₂,H.rate,H.shift_nn hq] with i ha' hb' hc' hd' hi u v hr hv
  have hx := u.npos
  have he : L*(T/L*d i) = T*d i := by field_simp
  refine ⟨u,v,by positivity,by positivity,hr.1,hr.2,fun t ht => ?_,fun t ht => ?_,
    fun t ht => ?_,fun t ht => ?_⟩
  · rw [he]
    exact (ha' t ht).trans (by
      change A*((X i).n (r i)*d i) ≤ _
      linarith only [mul_le_mul_of_nonneg_right (show A ≤ T by unfold T; linarith)
        (mul_nonneg hx.le hi)])
  · rw [he]
    exact (hb' t ht).trans (by
      change B*((X i).n (r i)*d i) ≤ _
      linarith only [mul_le_mul_of_nonneg_right (show B ≤ T by unfold T; linarith)
        (mul_nonneg hx.le hi)])
  · refine (hc' t ht).trans ?_
    change C*(shift h d q i*((X i).n (r i)*mass ((X i).n (r i)) t)) ≤ _
    rw [mul_add,← mul_assoc L (T/L),mul_div_cancel₀ _ hl.ne']
    have hm := Speed.mass_pos hx ht.1
    have hh' := u.tol.1
    linarith only [mul_le_mul_of_nonneg_right (show C ≤ T by unfold T; linarith)
      (mul_nonneg hv (mul_pos hx hm).le),
      show 0 ≤ L*(tolerance L (h i)*(T/L*d i))*(X i).n (r i)*mass ((X i).n (r i)) t by positivity]
  · rw [he]
    exact (hd' t ht).trans (mul_le_mul_of_nonneg_right (by unfold T; linarith) hi)

theorem shift_le (hd : q =O[l] d) : shift h d q =O[l] d :=
  (H.zoom.hb.mul_const_order (isBigO_refl d l)).add hd

theorem variation (C : ℝ) (hd : q =O[l] d) :
    (fun i => C*d i+C*shift h d q i) =O[l] d :=
  ((isBigO_refl d l).const_mul_left C).add ((H.shift_le hd).const_mul_left C)

end Falling
end KineticCanards.Passage
