module
public import Solution.PairForcing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! All fixed orders of the joint differences, including vanishing input distance. -/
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


namespace Close
variable (H : Close l K b X Y d)
include H

theorem compare {n : ℕ} (hn : Even n) (h : n = 0 ∨ disturbance K b X Y =O[zone l] lift d) :
    ((fun p => mean (joint K b X Y p) (fun z => gapU z^(n+2))) =O[zone l]
      fun p => (lift d p)^(n+2)) ∧
    ((fun p => mean (joint K b X Y p) (fun z => (gapV (lift (root X) p) z)^(n+2))) =O[zone l]
      fun p => (lift d p)^(n+2)) := by
  let F := moment K b X Y (fun _ => gapU) n
  let G := moment K b X Y (fun y => gapV (root X y)) n
  obtain ⟨C,hc,hh⟩ := H.forcing hn h
  let A (y : ι) := C*d y^(n+2)
  have hf : ∀ᶠ y in l, DriftIneq (X y).input.c (F y) (G y) 100 8 (A y) := by
    refine H.inequality (v := fun p z => source n (gapU z) (rateU K b X Y p z) (noiseGap X Y p))
      (a := fun _ => (↑(n+2:ℕ):ℝ)) hn H.boundU (Eventually.of_forall fun _ => by positivity) ?_ ?_
    · filter_upwards [H.fst.pos,(initial l).eventually H.same] with p hp he
      exact voltage_flux hp he K b n
    filter_upwards [H.full,H.zero,H.voltage_change.regular,hh] with p hp he hg ha
    have hv := voltage_bound (L := gapU) (M := gapV (lift (root X) p)) hp hn
      (regular_main p) hg he (H.monotone p) (disturbance K b X Y p) (noiseGap X Y p)
    exact hv.trans (add_le_add le_rfl ha.1)
  have hg : ∀ᶠ y in l, DriftIneq (X y).input.c (G y) (F y) (1/16) (1/8) (A y) := by
    refine H.inequality (v := fun p z => source n (gapV (lift (root X) p) z) (rateV b X Y p z) 0)
      (a := fun y => (↑(n+2:ℕ):ℝ)*root X y^2) hn H.boundV ?_ ?_ ?_
    · exact H.fst.positive.mono fun y hy => by positivity
    · filter_upwards [H.fst.pos,(initial l).eventually H.same] with p hp he
      exact recovery_flux hp he K b n
    filter_upwards [H.full,H.recovery_change.regular,hh] with p hp hg ha
    have hv := recovery_bound hp hn H.params.coupling.1 hg gapU (gapV (lift (root X) p))
    exact hv.trans (add_le_add le_rfl ha.2)
  have hb : ∀ᶠ p in zone l, readAt F p ≤ 3*C*lift d p^(n+2) ∧ readAt G p ≤ 22*C*lift d p^(n+2) := by
    apply zone_iff.mpr
    filter_upwards [hf,hg,H.fst.long] with y hy hz hl
    have hu := coupled_high hy hz hl (mul_nonneg hc.le ((even_more hn).pow_nonneg (d y)))
    intro i s hs
    rw [mul_assoc,mul_assoc (22:ℝ)]
    exact ⟨(hy.bound.le i hs).trans hu.1,(hz.bound.le i hs).trans hu.2⟩
  constructor
  · refine IsBigO.by_le (show 0 ≤ 3*C by positivity) ?_
    filter_upwards [hb] with p hp
    exact (abs_of_nonneg (mean_nonneg _ _ fun z => (even_more hn).pow_nonneg _)).trans_le hp.1
  refine IsBigO.by_le (show 0 ≤ 22*C by positivity) ?_
  filter_upwards [hb] with p hp
  exact (abs_of_nonneg (mean_nonneg _ _ fun z => (even_more hn).pow_nonneg _)).trans_le hp.2

theorem force : disturbance K b X Y =O[zone l] lift d :=
  H.feedback (H.compare (Even.zero : Even (0:ℕ)) (.inl rfl)).1

theorem voltage : Scale (zone l) (joint K b X Y) (fun _ => gapU) (lift d) := by
  refine Scale.of_even H.full H.boundU.regular fun n => ?_
  rw [Nat.mul_add,Nat.mul_one]
  exact (H.compare (even_two_mul n) (.inr H.force)).1

theorem recovery : Scale (zone l) (joint K b X Y)
    (fun p => gapV (lift (root X) p)) (lift d) := by
  refine Scale.of_even H.full H.boundV.regular fun n => ?_
  rw [Nat.mul_add,Nat.mul_one]
  exact (H.compare (even_two_mul n) (.inr H.force)).2

end Close
end KineticCanards.Response
