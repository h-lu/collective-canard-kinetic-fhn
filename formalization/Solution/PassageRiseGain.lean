module
public import Solution.PassageRiseSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Acceleration and the actual positive damping and gain of the fold update. -/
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

theorem acceleration (hq : q =O[l] d) :
    Twin (line l) (axes d) (upAcc P r X) (upAcc P r Y) (pulse L R r) := by
  obtain ⟨C,hc,hm⟩ := H.compare hq
  have aux {Z : ι → Leg} (hz : ∀ᶠ i in l, Leg.Up P L (R i) (r i) (h i) (Z i)) :
      upAcc P r Z =O[line l] pulse L R r := by
    refine isBigO_iff.mpr ⟨Rise.accel L,across_iff.mpr ?_⟩
    filter_upwards [hz,across_iff.mp H.pulse_pos] with i hi hp
    intro t ht
    rw [Real.norm_of_nonneg (hp t ht).le]
    change |hi.equation.constPart t+hi.equation.linPart t*up P r Z (i,t)| ≤ _
    rw [hi.equation.lin]
    exact hi.equation.rhs_bound hi.tame hi.solution ht
  refine ⟨aux H.up₁,aux H.up₂,isBigO_iff.mpr ⟨Rise.accelLip L*C,across_iff.mpr ?_⟩⟩
  filter_upwards [hm,H.step,across_iff.mp H.pulse_pos] with i hi hn hp
  obtain ⟨u,v,hv⟩ := hi
  intro t ht
  rw [Real.norm_of_nonneg (mul_nonneg (hp t ht).le (show 0 ≤ axes d (i,t) from hn))]
  change |(u.equation.constPart t+u.equation.linPart t*up P r X (i,t)) -
    (v.equation.constPart t+v.equation.linPart t*up P r Y (i,t))| ≤ _
  rw [u.equation.lin,v.equation.lin]
  exact (u.equation.rhs_vary _ u.tame v.tame u.solution v.solution hv ht).trans_eq
    (by unfold axes pulse count; ring)

open Seam
omit H in
theorem restricted (l : Filter ι) {a : ℝ} (ha : 0 ≤ a) :
    Inner l a ≤ line l := by
  apply le_def.mpr
  intro s hs
  exact across_iff.mpr ((across_iff.mp hs).mono fun _ hi _ ht =>
    hi _ ⟨ha.trans ht.1.le,ht.2.le⟩)

omit H in
theorem strength_pos (hl : 4 ≤ L) : strength L ∈ Ioc 0 1 := by
  have : 0 < L := by linarith
  unfold strength
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by nlinarith)⟩

omit H in
theorem side (S : Zoom l R r h) (hl : 4 ≤ L)
    (hx : ∀ᶠ i in l, Leg.Up P L (R i) (r i) (h i) (X i)) :
    Seam.Side l (1/2) (strength L) (count R r) r (fun i => ((X i).patch P (r i)).D)
      (fun i => ((X i).patch P (r i)).U) := by
  have ha : Icc (1/2:ℝ) 1 ⊆ seg := Icc_subset_Icc_left (by norm_num)
  have hb := strength_pos hl
  have hp : 0 < L := by linarith
  refine ⟨⟨hb.1,S.windows (by norm_num) hb,?_⟩,?_,S.rp,?_,?_⟩
  · exact hx.mono fun _ h _ ht => h.equation.damp_lower h.solution (ha (Ioo_subset_Icc_self ht))
  · filter_upwards [hx] with i hi
    refine ⟨?_,continuousOn_const⟩
    exact ((X i).stiff_cont P (r i)).continuousOn.div
      ((hi.turn_eq.speed_cont.mono ha).add ((X i).ref_cont P).continuousOn)
      (fun _ ht => (hi.equation.amp_pos hi.solution (ha ht)).ne')
  · exact IsBigO.by_le (C := L^2) (sq_nonneg _) (across_iff.mpr
      (hx.mono fun _ h _ ht => h.equation.damp_upper h.solution (ha (Ioo_subset_Icc_self ht))))
  refine ⟨1/L,by positivity,?_⟩
  filter_upwards [hx,S.scale] with i hi he
  intro t _
  change 1/L*(r i*√(count R r i)) ≤ 2*(X i).E
  rw [he,one_div,inv_mul_le_iff₀ hp]
  linarith [hi.le,mul_pos hp hi.ep]

theorem patch (hq : q =O[l] d) :
    Seam.Patch.Pair l (1/2) (strength L) (count R r) r d
      (fun i => (X i).patch P (r i)) (fun i => (Y i).patch P (r i)) := by
  have hm : Tendsto id (Inner l (1/2)) (line l) := tendsto_id.mono_left (restricted _ (by norm_num))
  have hn := H.zoom.scale
  have hf : ∀ᶠ p in line l, R p.1 = r p.1*√(count R r p.1) :=
    (line_fst l).eventually (hn.mono fun _ h => h.symm)
  refine ⟨side H.zoom H.large H.up₁,side H.zoom H.large H.up₂,H.step,?_,
    ((H.endpoint.const_mul 2 |>.comp (line_fst l)).rhs hf).comp hm⟩
  have hv := (H.bdd hq).add H.target
  have ho (Z : ι → Leg) (hg : (fun _ => (1:ℝ)) =O[line l] atLine Z (Leg.ref P)) :
      (fun _ => (1:ℝ)) =O[line l] fun p => up P r Z p+atLine Z (Leg.ref P) p := by
    refine hg.trans (IsBigO.by_pos (Eventually.of_forall fun p => ?_))
    exact ⟨(P.b_pos _ _).le,le_add_of_nonneg_left (sqrt_nonneg _)⟩
  exact (H.stiff_scale.div_bdd hv (ho X H.away_target.1) (ho Y H.away_target.2)).comp hm

end Rising
end KineticCanards.Passage
