module
public import Solution.PassageInner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform error in the update, including its small Lipschitz constant for trial parameters. -/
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

namespace Rising
variable (H : Rising l P L R r h d q X Y)
include H

open Seam

theorem width_h : (fun p => R p.1*h p.1) =O[Inner l (1/2)] width (count R r) (fun i => r i*h i) := by
  apply IsBigO.by_pos
  apply across_iff.mpr
  filter_upwards [H.zoom.scale,H.zoom.pos,H.zoom.hp,H.zoom.rp,H.zoom.np] with i hi hr hp hs hn
  intro t ht
  have hh := mul_nonneg hn.le (sub_nonneg.mpr ht.2.le)
  refine ⟨mul_nonneg hr.le hp.le,?_⟩
  unfold width
  change R i*h i ≤ r i*h i*(√(count R r i)+drag (count R r i) t)
  change 0 ≤ drag (count R r i) t at hh
  linarith only [congrArg (fun x => x*h i) hi,mul_nonneg (mul_pos hs hp).le hh]

theorem width_z : (fun p => R p.1*(R p.1*(1-p.2))) =O[Inner l (1/2)]
    width (count R r) (fun i => r i*h i) := by
  apply IsBigO.by_pos
  apply across_iff.mpr
  filter_upwards [H.zoom.scale,H.zoom.pos,H.zoom.hp,H.zoom.rp,H.zoom.np,H.zoom.le]
    with i hi hr hp hs hn hl
  intro t ht
  have hx := sub_nonneg.mpr ht.2.le
  have he : R i^2 = r i^2*count R r i := by
    rw [← hi,mul_pow,sq_sqrt hn.le]
  refine ⟨mul_nonneg hr.le (mul_nonneg hr.le hx),?_⟩
  change R i*(R i*(1-t)) ≤ r i*h i*(√(count R r i)+count R r i*(1-t))
  linarith only [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ r i*count R r i*(1-t) by positivity),
    mul_nonneg (mul_pos hs hp).le (sqrt_nonneg (count R r i)),
    congrArg (fun x => x*(1-t)) he]

theorem load (hq : q =O[l] d) (hd : d =O[l] w) (hw : q =O[l] fun i => h i*w i) :
    Twin (Inner l (1/2)) (axes w)
      (values fun i => (X i).source P (r i)) (values fun i => (Y i).source P (r i))
      (width (count R r) (fun i => r i*h i)) := by
  have hm := inner_pos l
  have hf : Tendsto Prod.fst (Inner l (1/2)) l := across_fst _ _
  have hv := ((H.angle.const_mul 2).times H.endpoint).comp hf |>.enlarge (hd.comp_tendsto hf)
  have hg := ((H.flow.comp hm).enlarge (hd.comp_tendsto hf))
  have hu := (((H.tracking hq).trans (H.zoom.hrel.comp_tendsto hf)).const_mul b).enlarge
    (hd.comp_tendsto hf)
  have hh := (((hv.mul hg).trans H.width_z).add ((hv.mul hu).trans H.width_h)).sub
    ((hv.mul (H.imposed hw)).trans H.width_h)
  refine hh.congr (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
  all_goals simp only [values,Leg.source,atLine,up,coeff,id_eq]; ring

theorem control (hs : ∀ᶠ i in l, (X i).s = s) (hq : q =O[l] d) (hd : d =O[l] w)
    (hw : q =O[l] fun i => h i*w i) :
    Seam.Patch.Control l (1/2) s (count R r) w (fun i => r i*h i)
      (fun i => (X i).bias-P.planar (X i).σ) (fun i => (Y i).bias-P.planar (Y i).σ)
      (fun i => (X i).patch P (r i)) (fun i => (Y i).patch P (r i)) := by
  refine ⟨(H.zoom.rnn.and H.zoom.hnn).mono fun _ hi => mul_nonneg hi.1 hi.2,?_,
    (fun i => (X i).source P (r i)),(fun i => (Y i).source P (r i)),?_,?_,H.load hq hd hw⟩
  · have hp := line_at l (t := 1/2) (by norm_num)
    have hi := (((H.bdd hq).pow 2).sub (H.target.pow 2)).comp hp
    refine ((hi.enlarge hd).trans (by simpa using H.zoom.r_load)).congr ?_ ?_
    · exact H.up₁.mono fun i hi => by
        change (X i).up P (r i) (1/2)^2-_ = (X i).rising P (r i) (1/2)-_
        rw [Leg.up,hi.turn_eq.speed_sq (by norm_num : (1/2:ℝ) ∈ seg)]
        rfl
    exact H.up₂.mono fun i hi => by
      change (Y i).up P (r i) (1/2)^2-_ = (Y i).rising P (r i) (1/2)-_
      rw [Leg.up,hi.turn_eq.speed_sq (by norm_num : (1/2:ℝ) ∈ seg)]
      rfl
  · filter_upwards [hs,H.up₁] with i h hi
    rw [← h]
    exact hi.fits
  filter_upwards [hs,H.up₂,H.sign] with i h hi he
  rw [← h,he]
  exact hi.fits

end Rising
end KineticCanards.Passage
