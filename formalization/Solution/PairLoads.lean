module
public import Solution.PastScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Separate the monotone part of the paired drift from the input and clock changes. -/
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


def mainU (K : ℝ) (X : ι → Slice) (p : Zone ι) (z : Duo) :=
  driftU K (lift (sigma X) p) (stateX X p) 0 (U z.1) 0 -
  driftU K (lift (sigma X) p) (stateX X p) 0 (U z.2) 0
def loadU (K b : ℝ) (X Y : ι → Slice) (p : Zone ι) (z : Duo) :=
  let u := U z.2
  let v := lift (root Y) p*V z.2
  driftU K (lift (sigma X) p) (stateX X p) 0 u 0 -
  driftU K (lift (sigma Y) p) (stateX Y p) 0 u 0 -
    (ratio X Y p-1)*driftU K (lift (sigma Y) p) (stateX Y p) (forceIn K b Y p) u v
def loadV (b : ℝ) (X Y : ι → Slice) (p : Zone ι) (z : Duo) :=
  -(ratio X Y p-1)*(U z.2-b*(lift (root Y) p*V z.2))
def disturbance (K b : ℝ) (X Y : ι → Slice) (p : Zone ι) :=
  forceIn K b X p-forceIn K b Y p

namespace Close
variable (H : Close l K b X Y d)
include H

theorem heights : Twin (zone l) (lift d) (stateX X) (stateX Y) (fun _ => 1) :=
  Twin.one H.fst.height H.snd.height H.near

theorem amplitudes : Twin (zone l) (lift d) (lift (sigma X)) (lift (sigma Y)) (fun _ => 1) :=
  Twin.one H.fst.size H.snd.size (H.deviation.comp_tendsto (initial l))

theorem recovery_change : Scale (zone l) (joint K b X Y) (loadV b X Y) (lift d) :=
  (Scale.scalar H.full H.change).neg.times (H.rightU.sub (H.rightV.const_mul b))

theorem voltage_change : Scale (zone l) (joint K b X Y) (loadU K b X Y) (lift d) := by
  have hs := H.amplitudes
  have hx := H.heights
  have ha := hx.times hx
  have hb := hs.times hx
  have hc := hs.times hs
  have ht := (Scale.scalar H.full (isBigO_const_one ℝ (K-1) (zone l))).add (Scale.scalar H.full ha.snd)
  have hi := ((ht.add ((Scale.scalar H.full hb.snd).times H.rightU)).add
    (((Scale.scalar H.full hc.snd).times (H.rightU.bpow 2)).mul_const (1/3))).neg.times H.rightU
  have hj := (hi.sub (Scale.scalar H.full (force_bound K b Y))).sub H.rightV
  have hk := (((Scale.scalar H.full ha.gap).add ((Scale.scalar H.full hb.gap).times H.rightU)).add
    (((Scale.scalar H.full hc.gap).times (H.rightU.bpow 2)).mul_const (1/3))).neg.times H.rightU
  refine (hk.sub ((Scale.scalar H.full H.change).times hj)).congr (Eventually.of_forall ?_)
  intro p z
  unfold loadU driftU damp
  dsimp only
  ring

theorem monotone : ∀ p : Zone ι, ∀ z, gapU z*mainU K X p z ≤ -127*(gapU z)^2 :=
  fun _ _ => secant H.params.strong _ _ _ _ _ _

omit H in
theorem regular_main : ∀ p : Zone ι, Moderate (mainU K X p) := by
  have aux (f : Duo → ℝ) (hf : Moderate f) (x σ : ℝ) :
      Moderate (fun z => driftU K σ x 0 (f z) 0) := by
    simp only [driftU,damp,div_eq_mul_inv]
    exact (((((Moderate.const (K-1+x^2)).add ((Moderate.const _).mul hf)).add
      (((Moderate.const _).mul (hf.pow 2)).mul (Moderate.const _))).neg.mul hf).sub
      (Moderate.const _)).sub (Moderate.const _)
  intro p
  exact (aux _ ((Probe.linear_bound fstL).coord 0) _ _).sub
    (aux _ ((Probe.linear_bound sndL).coord 0) _ _)

end Close
end KineticCanards.Response
