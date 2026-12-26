module
public import Solution.PassageFallWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform descending velocity and acceleration, including their changes with the input. -/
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

theorem fx : FallWeight l P L R r h X := ⟨H.large,H.down₁⟩
theorem fy : FallWeight l P L R r h Y := ⟨H.large,H.down₂⟩

theorem speed (hq : ∀ᶠ i in l, 0 ≤ q i) (hd : q =O[l] d) :
    Twin (line l) (axes d) (down P r X) (down P r Y) (bot R r) := by
  obtain ⟨C,hc,hv⟩ := H.compare hq
  refine ⟨H.fx.bdd,H.fy.bdd,?_⟩
  have he := ((H.variation C hd).const_mul_left (Speed.Fall.cost L)).const_mul_left 2
  apply by_estimate _ (H.fx.bot_le.mul (he.comp_tendsto (line_fst l)))
  apply across_iff.mpr
  filter_upwards [hv] with i hi
  obtain ⟨u,v,hn⟩ := hi
  intro t ht
  exact (u.equation.vary _ u.solution v.solution hn ht).trans_eq (mul_comm ..)

theorem acceleration (hq : ∀ᶠ i in l, 0 ≤ q i) (hd : q =O[l] d) :
    Twin (line l) (axes d) (downAcc P r X) (downAcc P r Y) (cost R r) := by
  obtain ⟨C,hc,hv⟩ := H.compare hq
  refine ⟨H.fx.acc,H.fy.acc,?_⟩
  have he := (H.variation C hd).const_mul_left (Speed.Fall.accLip L)
  apply by_estimate _ (H.fx.cost_le.mul (he.comp_tendsto (line_fst l)))
  apply across_iff.mpr
  filter_upwards [hv] with i hi
  obtain ⟨u,v,hn⟩ := hi
  intro t ht
  refine (u.equation.acc_vary _ u.solution v.solution hn ht).trans_eq ?_
  simp only [costAt,countAt,gridAt,Function.comp_apply]
  ring

theorem log_order (C : ℝ) (hd : q =O[l] d) : (fun i =>
    Speed.Fall.logCost L (C*d i) (C*shift h d q i)) =O[l] d := by
  unfold Speed.Fall.logCost Speed.Fall.baseCost Speed.Fall.fullCost
  exact (((isBigO_refl d l).const_mul_left C).const_mul_left _).add
    (((H.variation C hd).const_mul_left _).const_mul_left _)

theorem ext_order (C : ℝ) (hd : q =O[l] d) (hw : d =O[l] w)
    (hq : q =O[l] fun i => h i*w i) :
    (fun i => Speed.Fall.extCost L (tolerance L (h i)) (C*d i) (C*shift h d q i)) =O[l]
      fun i => h i*w i := by
  have hh : (fun i => tolerance L (h i)) =O[l] h := (isBigO_refl h l).const_mul_left _
  have hg : shift h d q =O[l] fun i => h i*w i := ((isBigO_refl h l).mul hw).add hq
  unfold Speed.Fall.extCost Speed.Fall.fullCost
  exact (((hh.mul (hw.const_mul_left C)).add (hg.const_mul_left C)).const_mul_left _).add
    ((hh.const_mul_left (8*L)).mul (((H.variation C hd).trans hw).const_mul_left _))

end Falling

namespace FallWeight
variable (H : FallWeight l P L R r h X)
include H

theorem logs (S : Zoom l R r h) : (fun i => 1+Speed.Fall.logs (countAt r X i) 1) =O[l]
    fun i => h i*count R r i := by
  have hl : 0 < L := by linarith [H.large]
  refine IsBigO.by_le (C := 1+L) (by positivity) ?_
  filter_upwards [H.sizes,H.good,S.small,S.inv_size] with i hi hu hr hh
  have hn : 0 < count R r i := hu.np
  have h₀ : √(count R r i) ≤ h i*count R r i := by
    have hy := sqrt_le_sqrt hh
    rw [sqrt_div zero_le_one,sqrt_one] at hy
    have hx := (div_le_iff₀ (sqrt_pos.mpr hn)).mp (hy.trans hr.2)
    have hc := mul_le_mul_of_nonneg_right hx (sqrt_nonneg (count R r i))
    rw [mul_assoc,← sq,sq_sqrt hn.le,one_mul] at hc
    exact hc
  have he := sqrt_le_sqrt hi
  rw [sqrt_mul (sq_nonneg L),sqrt_sq hl.le] at he
  rw [Speed.Fall.logs,mul_one,abs_of_nonneg (add_nonneg zero_le_one
    (log_nonneg (le_add_of_nonneg_right (sqrt_nonneg _))))]
  have h₁ : 1 ≤ h i*count R r i := hu.lower
  linarith only [h₁,log_le_sub_one_of_pos
    (show 0 < 1+√(countAt r X i) by positivity),he,mul_le_mul_of_nonneg_left h₀ hl.le]

theorem weight : (fun i => Speed.weight (countAt r X i) 1) =O[l] count R r := by
  have hi := H.bot_le.comp_tendsto (line_at l (t := 1) (by simp))
  refine hi.trans (IsBigO.by_le (C := 2) two_pos.le ?_)
  filter_upwards [H.good] with i hu
  change |Speed.weight (span (r i) (R i)) 1| ≤ 2*span (r i) (R i)
  rw [Speed.weight,mul_one,abs_of_pos (add_pos hu.np (sqrt_pos.mpr hu.np))]
  linarith only [hu.scales.sq]

end FallWeight
end KineticCanards.Passage
