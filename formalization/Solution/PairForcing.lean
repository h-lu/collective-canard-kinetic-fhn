module
public import Solution.PastCoupled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Forcing bounds and a common moment comparison for every observed linear difference. -/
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


def amount (K b : ℝ) (X Y : ι → Slice) (n : ℕ) (p : Zone ι) :=
  mean (joint K b X Y p) (fun z => (loadU K b X Y p z-adjustment n (disturbance K b X Y p))^(n+2))+
    (((n:ℝ)+1)*noiseGap X Y p)^(n+2)

def amountV (K b : ℝ) (X Y : ι → Slice) (n : ℕ) (p : Zone ι) :=
  mean (joint K b X Y p) (fun z => (2*loadV b X Y p z)^(n+2))

def moment (K b : ℝ) (X Y : ι → Slice) (L : ι → Duo →L[ℝ] ℝ) (n : ℕ) (y : ι) : Signal ℝ :=
  fun i t => mean (joint K b X Y (y,i,t)) (fun z => L y z^(n+2))

theorem Scale.even [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : ι → ProbabilityMeasure E} {f : ι → E → ℝ} {m : ℕ}
    (H : Scale l μ f d) (hm : Even m) :
    (fun i => mean (μ i) (fun p => f i p^m)) =O[l] fun i => d i^m := by
  simpa only [hm.pow_abs] using H.order m

namespace Close
variable (H : Close l K b X Y d)
include H

theorem forcing {n : ℕ} (hn : Even n) (h : n = 0 ∨ disturbance K b X Y =O[zone l] lift d) :
    ∃ C > 0, ∀ᶠ p in zone l, amount K b X Y n p ≤ C*lift d p^(n+2) ∧
      amountV K b X Y n p ≤ C*lift d p^(n+2) := by
  have he := even_more hn
  have hd : (fun p => adjustment n (disturbance K b X Y p)) =O[zone l] lift d := by
    by_cases hh : n = 0
    · simp only [adjustment,hh,ite_true]
      exact isBigO_zero _ _
    simpa [adjustment,hh] using h.resolve_left hh
  have h₁ : amount K b X Y n =O[zone l] fun p => lift d p^(n+2) :=
    ((H.voltage_change.sub (Scale.scalar H.full hd)).even he).add
      ((H.noise_change.const_mul_left ((n:ℝ)+1)).pow _)
  have h₂ : amountV K b X Y n =O[zone l] fun p => lift d p^(n+2) :=
    (H.recovery_change.const_mul 2).even he
  have hp : ∀ᶠ p in zone l, 0 ≤ lift d p^(n+2) := Eventually.of_forall fun _ => he.pow_nonneg _
  obtain ⟨A,ha,hA⟩ := h₁.positive_bound hp
  obtain ⟨B,hb,hB⟩ := h₂.positive_bound hp
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hA,hB,hp] with p h₁ h₂ hp
  rw [add_mul]
  exact ⟨(le_abs_self _).trans (h₁.trans (le_add_of_nonneg_right (mul_nonneg hb.le hp))),
    (le_abs_self _).trans (h₂.trans (le_add_of_nonneg_left (mul_nonneg ha.le hp)))⟩

theorem inequality {n : ℕ} (hn : Even n) {L : ι → Duo →L[ℝ] ℝ} {m k : ℝ} {a C : ι → ℝ}
    {g : ι → Signal ℝ} {v : Zone ι → Duo → ℝ}
    (hL : Scale (zone l) (joint K b X Y) (fun p => L p.1) (fun _ => 1))
    (ha : ∀ᶠ y in l, 0 < a y)
    (he : ∀ᶠ p in zone l, ∀ z, powerFlux K b X Y p (L p.1) n z = clock X p*a p.1*v p z)
    (hb : ∀ᶠ p in zone l, mean (joint K b X Y p) (v p) ≤
      -m*readAt (moment K b X Y L n) p + k*readAt g p + lift C p) :
    ∀ᶠ y in l, DriftIneq (X y).input.c (moment K b X Y L n y) (g y) m k (C y) := by
  have hi := hL.even (even_more hn)
  simp only [one_pow] at hi
  obtain ⟨B,_,hB⟩ := hi.fixed_bound
  filter_upwards [H.fst.valid,H.snd.valid,ha,zone_iff.mp he,zone_iff.mp hb,zone_iff.mp hB]
    with y hx hy hp hd hq hh
  have hu (i : ℕ) := Pair.identity H.params hx hy i ((Probe.linear (L y)).pow (n+2))
  refine ⟨fun i => (hu i).cont,?_,⟨B,fun i t ht => (le_abs_self _).trans (hh i t ht)⟩,
    a y,hp,?_⟩
  · intro i
    simp only [moment,joint,readAt,Pair.glued_joint H.params hx hy i]
  intro i s hs
  have ht := Ioo_subset_Icc_self hs
  refine ⟨_,((hu i).deriv s hs).congr_deriv ?_,hq i s ht⟩
  rw [one_mul]
  exact (mean_congr _ (hd i s ht)).trans (mean_mul ..)

end Close
end KineticCanards.Response
