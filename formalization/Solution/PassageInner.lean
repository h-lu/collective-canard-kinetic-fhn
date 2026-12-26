module
public import Solution.PassageRiseGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Size of the inlet weight and of the velocity error on the inner part of each rising piece. -/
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

omit H in
theorem inner_pos (l : Filter ι) : Tendsto id (Inner l (1/2)) (line l) :=
  tendsto_id.mono_left (restricted _ (by norm_num))

theorem inlet : upWeight L R r =O[Inner l (1/2)] fun _ => (1:ℝ) := by
  refine IsBigO.by_const (C := 2) (across_iff.mpr ?_)
  filter_upwards [H.first,across_iff.mp H.weight_pos] with i hi hp
  intro t ht
  rw [abs_of_pos (hp t ⟨by linarith [ht.1],ht.2.le⟩)]
  unfold upWeight Leg.upLoad
  change 1+span (r i) (R i)/R i*layer _ (span (r i) (R i)) t ≤ _
  rw [div_mul_eq_mul_div]
  linarith [(div_le_one hi.pos).mpr (hi.scales.layer_late ht.1.le)]

theorem edge_size : edge L R r =O[Inner l (1/2)] axes r := by
  refine IsBigO.by_le (C := 2) (by norm_num) (across_iff.mpr ?_)
  filter_upwards [H.up₁,H.zoom.scale,H.zoom.inv_size] with i hi he hs
  intro t ht
  have ht' : t ∈ seg := ⟨by linarith [ht.1],ht.2.le⟩
  have hn := hi.np
  have hl := hi.scales.layer_late ht.1.le
  have hh : layer (relax L) (span (r i) (R i)) t ≤ r i := by
    have hx : 1 ≤ √(span (r i) (R i)) := hi.scales.one
    change r i*√(span (r i) (R i)) = R i at he
    apply le_of_mul_le_mul_left _ hn
    linarith only [hl,he,mul_le_mul_of_nonneg_left hi.scales.sq hi.rp.le]
  have hu := hi.scales.den_pos ht'
  have hv : R i*kernel (span (r i) (R i)) t ≤ r i := by
    rw [kernel,mul_one_div,div_le_iff₀ hu]
    exact he.ge.trans (mul_le_mul_of_nonneg_left (hi.scales.den ht') hi.rp.le)
  rw [abs_of_pos (show 0 < edge L R r (i,t) from hi.tame.window.error_pos ht')]
  unfold edge count Speed.error axes
  linarith only [hh,hv]

theorem tracking (hq : q =O[l] d) : Twin (Inner l (1/2)) (axes d)
    (fun p => up P r X p-atLine X (Leg.ref P) p)
    (fun p => up P r Y p-atLine Y (Leg.ref P) p) (axes r) :=
  ((H.track hq).comp (inner_pos l)).trans H.edge_size

theorem imposed (hw : q =O[l] fun i => h i*w i) :
    Twin (Inner l (1/2)) (axes w) (atLine X Leg.J) (atLine Y Leg.J) (axes h) := by
  have hf : Tendsto Prod.fst (Inner l (1/2)) l := across_fst _ _
  have hu := inner_pos l
  have hm : (fun p => h p.1*upWeight L R r p) =O[Inner l (1/2)] axes h :=
    (isBigO_refl (axes h) _).right_order H.inlet
  refine ⟨(H.J₁.comp_tendsto hu).trans hm,(H.J₂.comp_tendsto hu).trans hm,
    (H.input.comp_tendsto hu).trans ?_⟩
  exact H.inlet.mul_const_order (hw.comp_tendsto hf)

theorem flow : Twin (line l) (axes d)
    (fun p => P.flow (atLine X Leg.atPos p)-P.planar (X p.1).σ)
    (fun p => P.flow (atLine Y Leg.atPos p)-P.planar (Y p.1).σ)
    (fun p => R p.1*(1-p.2)) := by
  refine (H.z.mul_bdd (H.pos.smooth (divided_smooth P.flow_smooth))).congr
    (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
  · exact divided_eq P.flow_smooth (X p.1).σ ((X p.1).z p.2)
  exact divided_eq P.flow_smooth (Y p.1).σ ((Y p.1).z p.2)

end Rising
end KineticCanards.Passage
