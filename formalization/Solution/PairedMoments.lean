module
public import Solution.MomentOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pulling mixed moments through the two marginal maps of the joint law. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Tests
variable {X Y : ι → Slice} {φ ψ : ι → ℝ → ℝ} {f g : ℝ → ℝ}
variable {A B C : ι → Action} {d e w z : ι → ℝ}

variable {M N P Q : Zone ι → Action} {W : Zone ι → ℝ} {p : Zone ι}


namespace Close
variable {n : ℕ}
variable (H : Close l K b X Y d)
include H

theorem mixed_change
    (hy : Scale (zone l) (joint K b X Y) (fun _ z => V z.2^n) (fun _ => 1))
    (he : (fun p => mean (joint K b X Y p) (fun z => (V z.1^n-V z.2^n)^2))
      =O[zone l] fun p => lift e p^2) (hd : d =O[l] e) :
    OnTests (zone l) (fun p f => mix K b X n p f-mix K b Y n p f) (lift e) := by
  have hu : Moderate (fun z : Duo => V z.1^n) := ((Probe.linear_bound fstL).coord 1).pow n
  have hh := H.leftU.mixed_diff H.rightU H.voltage (R := fun _ z => V z.1^n)
    (e := lift e) (Eventually.of_forall fun _ => hu) hy he (hd.comp_tendsto (initial l))
  refine hh.congr ?_
  filter_upwards [H.first,H.second] with p h₁ h₂
  intro f hf
  have hm := ((probeV.basic.pow n).mul (probeU.basic.comp hf.moderate)).cont
  exact congrArg₂ (· - ·) (mean_preserved h₁ hm) (mean_preserved h₂ hm)

theorem gamma : Similar (zone l) (lift d) (mix K b X 0) (mix K b Y 0) (fun _ => 1) := by
  refine ⟨H.fst.gamma,H.snd.gamma,?_⟩
  simp only [one_mul]
  refine H.mixed_change (n := 0) ?_ ?_ (isBigO_refl ..)
  · simp only [pow_zero]
    exact Scale.scalar H.full (isBigO_refl ..)
  simp only [pow_zero,sub_self,zero_pow (by norm_num : 2 ≠ 0),mean_const]
  exact isBigO_zero .. 

theorem zeroth : Similar (zone l) (lift d) (eta K b X 0) (eta K b Y 0) (fun _ => 1) :=
  H.gamma.sub (H.reference.mul (H.gamma.eval (Nice.const 1)))

theorem lag_bdd : Twin (zone l) (lift d) (lag K b X) (lag K b Y) (fun _ => 1) :=
  H.zeroth.regular ((H.snd.eta_mass 0).mono fun _ h => h.toActs) Poisson.regular_H H.env

theorem nu_change (hy : Scale (zone l) (marginal K b Y) (fun _ => V) (fun _ => 1))
    (he : (fun p => mean (joint K b X Y p) (fun z => (V z.1-V z.2)^2))
      =O[zone l] fun p => lift e p^2) (hd : d =O[l] e) :
    OnTests (zone l) (fun p f => mix K b X 1 p f-mix K b Y 1 p f) (lift e) := by
  apply H.mixed_change _ _ hd
  · simp only [pow_one]; exact hy.back H.full (Probe.linear_bound sndL) H.second
  simpa only [pow_one] using he

end Close

theorem Scale.diff_pow [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : ι → ProbabilityMeasure E} {A B : ι → E → ℝ}
    (ha : Scale l μ A (fun _ => 1)) (hb : Scale l μ B (fun _ => 1))
    (hd : Scale l μ (fun i p => A i p-B i p) d) (n : ℕ) :
    Scale l μ (fun i p => A i p^n-B i p^n) d := by
  induction n with
  | zero =>
    simp only [pow_zero,sub_self]
    exact Scale.scalar ha.full (isBigO_zero ..)
  | succ n ih =>
    refine ((ih.times ha).add (hd.times (hb.bpow n))).congr (Eventually.of_forall ?_)
    intro i p; ring

theorem Close.all_mixed (H : Close l K b X Y d)
    (hx : Scale (zone l) (marginal K b X) (fun _ => V) (fun _ => 1))
    (hy : Scale (zone l) (marginal K b Y) (fun _ => V) (fun _ => 1))
    (hd : Scale (zone l) (joint K b X Y) (fun _ z => V z.1-V z.2) (lift d)) (n : ℕ) :
    Similar (zone l) (lift d) (mix K b X n) (mix K b Y n) (fun _ => 1) := by
  have hu := hx.back H.full (Probe.linear_bound fstL) H.first
  have hv := hy.back H.full (Probe.linear_bound sndL) H.second
  refine ⟨H.fst.voltage.mixed_test (hx.bpow n),H.snd.voltage.mixed_test (hy.bpow n),?_⟩
  simp only [one_mul]
  exact H.mixed_change (hv.bpow n) (hu.diff_pow hv hd n).sq (isBigO_refl ..)

end KineticCanards.Response
