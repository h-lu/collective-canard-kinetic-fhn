module
public import Solution.TraversalFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Stability for the two simultaneous fitting conditions, including zero data difference. -/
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


theorem Half.compare {F G : Trial → Trial} {x y : Trial} (hf : Half ρ F)
    (hx : box ρ x) (hy : box ρ y) (he : F x = x) (hg : G y = y) :
    ‖x-y‖ ≤ 2*‖F y-G y‖ := by
  have hb := hf.shrink x y hx hy
  have hh := norm_sub_le_norm_sub_add_norm_sub (F x) (F y) (G y)
  rw [he] at hb
  rw [he,hg] at hh
  rw [hg]
  linarith

namespace Solved
variable (H : Solved l P A L ρ R r h Z) (T : Solved l P A L ρ R r h W)
include H T

theorem difference (C : Change l L R r d q Z W) :
    (fun i => fitted P ρ r Z i-fitted P ρ r W i) =O[l] d := by
  let u := fitted P ρ r W
  have hv : Valid l P A L ρ R r h Z u := ⟨H.room,H.zoom,H.data,T.valid.trial⟩
  have hc : Coupled l P A L ρ R r h d q Z W u u :=
    ⟨C,hv,T.valid,by simp [isBigO_zero],by simp [isBigO_zero]⟩
  let w := fun i => d i + q i/h i
  have hw : d =O[l] w := by
    apply IsBigO.by_pos
    filter_upwards [C.nn,C.force,H.zoom.hp] with i hd hq hh
    exact ⟨hd,le_add_of_nonneg_right (by positivity)⟩
  have hn : ∀ᶠ i in l, 0 ≤ w i := by
    filter_upwards [C.nn,C.force,H.zoom.hp] with i hd hq hh
    exact add_nonneg hd (div_nonneg hq hh.le)
  have he : (fun i => h i*w i) =ᶠ[l] fun i => h i*d i+q i :=
    H.zoom.hp.mono fun i hi => by simp [w,mul_add,mul_div_cancel₀ _ hi.ne']
  have hq : q =O[l] fun i => h i*w i := by
    apply IsBigO.by_pos
    filter_upwards [C.nn,C.force,H.zoom.hp,he] with i hd hh hp hv
    rw [hv]
    exact ⟨hh,le_add_of_nonneg_left (by positivity)⟩
  have hh := (H.zoom.hb.mul_const_order (isBigO_refl d l)).add C.order
  have hg := (hc.step hw hn hq).diff.trans (hh.congr' he.symm EventuallyEq.rfl)
  refine IsBigO.trans ?_ hg
  refine isBigO_iff.mpr ⟨2,?_⟩
  filter_upwards [contraction H.room H.zoom H.data,H.chosen,T.chosen] with i hf hx hy
  exact hf.compare (F := (Z i).step P (r i)) (G := (W i).step P (r i)) hx.1 hy.1 hx.2 hy.2

theorem coupled (C : Change l L R r d q Z W) :
    Coupled l P A L ρ R r h d q Z W (fitted P ρ r Z) (fitted P ρ r W) := by
  have he := H.difference T C
  refine ⟨C,H.valid,T.valid,IsBigO.trans ?_ he,IsBigO.trans ?_ he⟩
  · exact isBigO_iff.mpr ⟨1,Eventually.of_forall fun i => by
      rw [one_mul]; exact norm_fst_le (fitted P ρ r Z i-fitted P ρ r W i)⟩
  exact isBigO_iff.mpr ⟨1,Eventually.of_forall fun i => by
    rw [one_mul]; exact norm_snd_le (fitted P ρ r Z i-fitted P ρ r W i)⟩

omit T in
theorem self : Coupled l P A L ρ R r h (fun _ => 0) (fun _ => 0) Z Z
    (fitted P ρ r Z) (fitted P ρ r Z) :=
  H.coupled H (change_refl _ _ _ _ (Eventually.of_forall fun _ => le_rfl))

end Solved
end KineticCanards.Passage
