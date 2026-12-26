module
public import Solution.PassageRiseFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Estimates of the imposed descending force in the local scale of each endpoint. -/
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

def countAt (r : ι → ℝ) (X : ι → Leg) (i : ι) := (X i).n (r i)
def gridAt (r : ι → ℝ) (X : ι → Leg) (p : ι × ℝ) := mass (countAt r X p.1) p.2
def cost (R r : ι → ℝ) (p : ι × ℝ) := count R r p.1*grid R r p
def costAt (r : ι → ℝ) (X : ι → Leg) (p : ι × ℝ) := countAt r X p.1*gridAt r X p
def shift (h d q : ι → ℝ) (i : ι) := h i*d i+q i

namespace Falling
variable (H : Falling l P L R r h d q X Y)
include H

theorem nle : count R r =O[l] countAt r X :=
  IsBigO.by_le (C := L^2) (sq_nonneg _) (H.first.mono fun _ hi =>
    (abs_of_pos hi.np).trans_le hi.span_lower)

theorem mass_pos : ∀ᶠ p in line l, 1 ≤ grid R r p :=
  across_iff.mpr (H.zoom.np.mono fun _ hi _ ht => mass_ge hi ht.1)

theorem weight_eq : ∀ᶠ p in line l, R p.1*downWeight R r p = cost R r p := by
  filter_upwards [(line_fst l).eventually H.zoom.pos] with p hp
  unfold downWeight Leg.downLoad cost grid
  rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem cle : cost R r =O[line l] costAt r X := by
  refine (H.nle.comp_tendsto (line_fst l)).mul (g₁ := axes (countAt r X)) (f₂ := grid R r)
    (g₂ := gridAt r X) (IsBigO.by_le (C := L^2) (sq_nonneg _) (across_iff.mpr ?_))
  filter_upwards [H.first] with i hi
  intro t ht
  rw [abs_of_pos (show 0 < grid R r (i,t) from Speed.mass_pos hi.np ht.1)]
  change 1+span (r i) (R i)*t ≤ L^2*(1+(X i).n (r i)*t)
  linarith only [show 1 ≤ L^2 by nlinarith [H.large],
    mul_le_mul_of_nonneg_right hi.span_lower ht.1]

theorem J₁ : atLine X Leg.J =O[line l] fun p => h p.1*downWeight R r p :=
  IsBigO.by_abs (across_iff.mpr (H.down₁.mono fun _ hi _ ht => hi.force _ ht))

theorem J₂ : atLine Y Leg.J =O[line l] fun p => h p.1*downWeight R r p :=
  IsBigO.by_abs (across_iff.mpr (H.down₂.mono fun _ hi _ ht => hi.force _ ht))

theorem shift_nn (hq : ∀ᶠ i in l, 0 ≤ q i) : ∀ᶠ i in l, 0 ≤ shift h d q i :=
  ((H.zoom.hnn.and H.step).and hq).mono fun _ hi => add_nonneg (mul_nonneg hi.1.1 hi.1.2) hi.2

theorem drive (hq : ∀ᶠ i in l, 0 ≤ q i) :
    (fun p => atLine X Leg.drive p-atLine Y Leg.drive p) =O[line l]
      fun p => shift h d q p.1*costAt r X p := by
  have hx : (fun i => h i*d i) =O[l] shift h d q := by
    exact IsBigO.by_pos (((H.zoom.hnn.and H.step).and hq).mono fun _ hi =>
      ⟨mul_nonneg hi.1.1 hi.1.2,le_add_of_nonneg_right hi.2⟩)
  have hy : q =O[l] shift h d q := IsBigO.by_pos
    (((H.zoom.hnn.and H.step).and hq).mono fun _ hi =>
      ⟨hi.2,le_add_of_nonneg_left (mul_nonneg hi.1.1 hi.1.2)⟩)
  refine IsBigO.trans ?_ ((isBigO_refl (axes (shift h d q)) _).mul H.cle)
  apply H.input_change H.J₁ H.input
  · refine IsBigO.trans ?_ ((hx.comp_tendsto (line_fst l)).mul (isBigO_refl _ _))
    apply IsBigO.by_le (C := 2) (by norm_num)
    filter_upwards [(line_fst l).eventually H.first,(line_fst l).eventually H.step,H.mass_pos]
      with p hi hd hm
    simp only [Function.comp_apply,cost,abs_of_nonneg (mul_nonneg hi.pos.le hd)]
    have he : 1 ≤ h p.1*count R r p.1*grid R r p := one_le_mul_of_one_le_of_one_le hi.lower hm
    linarith only [mul_le_mul_of_nonneg_right he hd,mul_le_mul_of_nonneg_right hi.radius hd]
  · refine ((hx.comp_tendsto (line_fst l)).mul (isBigO_refl _ _)).congr' ?_ .rfl
    filter_upwards [H.weight_eq] with p hp
    rw [← hp]
    simp only [Function.comp_apply]
    ring
  refine ((hy.comp_tendsto (line_fst l)).mul (isBigO_refl _ _)).congr' ?_ .rfl
  filter_upwards [H.weight_eq] with p hp
  rw [← hp]
  simp only [Function.comp_apply]
  ring

end Falling
end KineticCanards.Passage
