module
public import Solution.PastOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pullbacks of the uniform moment bounds and comparison of the physical clocks. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Mesh
variable {X Y : ι → Slice} {d e : ι → ℝ} {i : ℕ}


theorem Scale.back [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {μ : ι → ProbabilityMeasure E} {ν : ι → ProbabilityMeasure F} {f : ι → E → ℝ}
    (H : Scale l μ f d) (hv : ∀ᶠ i in l, Full (ν i)) {T : F → E} (ht : Moderate T)
    (hh : ∀ᶠ i in l, MeasurePreserving T (ν i).toMeasure (μ i).toMeasure) :
    Scale l ν (fun i p => f i (T p)) d := by
  refine ⟨hv,H.regular.mono fun _ hi => ht.comp hi,fun n => (H.order n).congr' ?_ .rfl⟩
  filter_upwards [hh,H.regular] with i hi hg
  exact (mean_preserved hi (hg.abs.pow n).cont).symm

theorem Scale.bpow [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : ι → ProbabilityMeasure E} {f : ι → E → ℝ}
    (H : Scale l μ f (fun _ => 1)) (n : ℕ) : Scale l μ (fun i p => f i p^n) (fun _ => 1) := by
  simpa using H.pow n

theorem Good.voltage (H : Good l K b X) : Scale (zone l) (marginal K b X) (fun _ => U)
    (fun _ => 1) := by
  refine ⟨H.cost.mono fun _ h => h.full,Eventually.of_forall fun _ => probeU.basic,fun n => ?_⟩
  simp only [one_pow]
  exact IsBigO.by_const <| H.cost.mono fun _ h =>
    (abs_of_nonneg (mean_rpow_nonneg ..)).trans_le (h.voltage n)

theorem Good.recovery (H : Good l K b X) : Scale (zone l) (marginal K b X)
    (fun p z => lift (root X) p * V z) (fun _ => 1) := by
  refine ⟨H.cost.mono fun _ h => h.full,Eventually.of_forall fun _ =>
    (Moderate.const _).mul probeV.basic,fun n => ?_⟩
  simp only [one_pow]
  apply IsBigO.by_const
  filter_upwards [H.cost,(initial l).eventually H.positive] with p hp hr
  exact (abs_of_nonneg (mean_rpow_nonneg ..)).trans_le (hp.recovery hr n)

def fstL := ContinuousLinearMap.fst ℝ Plane Plane
def sndL := ContinuousLinearMap.snd ℝ Plane Plane
def gapU : Duo →L[ℝ] ℝ := (axis 0).comp (fstL-sndL)
def gapV (r : ℝ) : Duo →L[ℝ] ℝ := (r/8) • (axis 1).comp (fstL-sndL)
theorem gapU_apply (p : Duo) : gapU p = U p.1-U p.2 := rfl
theorem gapV_apply (r : ℝ) (p : Duo) : gapV r p = r/8*(V p.1-V p.2) := rfl

namespace Close
variable (H : Close l K b X Y d)
include H

theorem leftU : Scale (zone l) (joint K b X Y) (fun _ z => U z.1) (fun _ => 1) :=
  H.fst.voltage.back H.full (Probe.linear_bound fstL) H.first
theorem rightU : Scale (zone l) (joint K b X Y) (fun _ z => U z.2) (fun _ => 1) :=
  H.snd.voltage.back H.full (Probe.linear_bound sndL) H.second
theorem leftV : Scale (zone l) (joint K b X Y) (fun p z => lift (root X) p * V z.1) (fun _ => 1) :=
  H.fst.recovery.back H.full (Probe.linear_bound fstL) H.first
theorem rightV : Scale (zone l) (joint K b X Y) (fun p z => lift (root Y) p * V z.2) (fun _ => 1) :=
  H.snd.recovery.back H.full (Probe.linear_bound sndL) H.second

theorem boundU : Scale (zone l) (joint K b X Y) (fun _ => gapU) (fun _ => 1) :=
  H.leftU.sub H.rightU

theorem boundV : Scale (zone l) (joint K b X Y) (fun p => gapV (lift (root X) p)) (fun _ => 1) := by
  refine ((H.leftV.sub H.rightV).mul_const (1/8)).congr ?_
  filter_upwards [(initial l).eventually H.same] with p hp
  intro z
  rw [gapV_apply,show lift (root X) p = lift (root Y) p from hp]; ring

theorem zero : ∀ᶠ p in zone l, mean (joint K b X Y p) gapU = 0 := by
  have hm (Z : ι → Slice) (h : Good l K b Z) : ∀ᶠ p in zone l, mean (marginal K b Z p) U = 0 :=
    zone_iff.mpr <| h.center.mono fun y hy i t ht => (hy i t ht).1
  filter_upwards [H.full,H.first,H.second,hm X H.fst,hm Y H.snd] with p hp h₁ h₂ hx hy
  have ha : Moderate (fun z : Duo => U z.1) := (Probe.linear_bound fstL).coord _
  have hb : Moderate (fun z : Duo => U z.2) := (Probe.linear_bound sndL).coord _
  simp only [show ⇑gapU = fun z => U z.1-U z.2 from rfl,hp.sub ha hb,
    mean_preserved h₁ probeU.basic.cont,mean_preserved h₂ probeU.basic.cont,hx,hy,sub_zero]

theorem noise_change :
    (fun p => √2*(1-√(ratio X Y p))) =O[zone l] lift d := by
  apply IsBigO.const_mul_left
  refine IsBigO.trans (IsBigO.by_abs ?_) H.change.norm_left
  filter_upwards [H.fst.pos,H.snd.pos] with p hp hq
  rw [Real.norm_eq_abs]
  have ht : 0 ≤ ratio X Y p := div_nonneg hq.le hp.le
  have he := sq_sqrt ht
  have hv := sqrt_nonneg (ratio X Y p)
  rw [show ratio X Y p-1 = (1-√(ratio X Y p))*(-(1+√(ratio X Y p))) by linarith,
    abs_mul,abs_neg,abs_of_nonneg (by linarith : 0 ≤ 1+√(ratio X Y p))]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
end Close
end KineticCanards.Response
