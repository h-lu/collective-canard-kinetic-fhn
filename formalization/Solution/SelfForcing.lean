module
public import Solution.Prescribed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Self-consistent velocity forcing on an arbitrary past of admissible maxima. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Circuit
open Variance Speed Passage Passage.Stage Response
open EvenDescent (right right_smooth right_deriv)


variable {K b Rm L A ρ s t : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {j : Stage} {n : ℕ}

variable {X Y : ι → Tape}

variable {U V : ι → Peaks} {J I : ι → Drive}


theorem Apart.mono {L R r d e : ℝ} {J I : Drive}
    (H : Apart L R r d J I) (G : Gauge L R r) (he : d ≤ e) : Apart L R r e J I :=
  fun n j t ht => (H n j t ht).trans (mul_le_mul_of_nonneg_right he (G.pos j ht).le)

theorem Apart.fixed {L R r h d : ℝ} {J I : Drive}
    (H : Ball L R r h J) (G : Ball L R r h I) (hw : Gauge L R r) (hd : 0 ≤ d)
    (he : ∀ e, d ≤ e → Apart L R r e J I → Apart L R r (e/2) J I) :
    Apart L R r d J I := by
  have hb (k : ℕ) : Apart L R r (d+(1/2:ℝ)^k*|2*h|) J I := by
    induction k with
    | zero => exact (H.near G).mono hw (by rw [pow_zero,one_mul]; linarith [le_abs_self (2*h)])
    | succ k ih =>
      exact (he _ (le_add_of_nonneg_right (by positivity)) ih).mono hw (by rw [pow_succ]; linarith)
  intro n j t ht
  have hh := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const |2*h|).const_add d
  simp only [zero_mul,add_zero] at hh
  exact ge_of_tendsto (hh.mul_const _) (Eventually.of_forall fun k => hb k n j t ht)

namespace Given
variable (H : Given l P A L ρ R r h U)
include H

theorem maps :
    ∀ᶠ i in l, ∀ J, Ball L (R i) (r i) (h i) J →
      Ball L (R i) (r i) (h i) ((U i).apply P ρ (r i) J) := by
  let I := fun i => {J | Ball L (R i) (r i) (h i) J}
  have hh := (H.comp (across_fst l I)).attached (J := Prod.snd) (across_mem l I)
  exact across_iff.mp hh.maps

theorem uniform (G : Given l P A L ρ R r h V) :
    ∀ᶠ i in l, ∀ J I d, Ball L (R i) (r i) (h i) J → Ball L (R i) (r i) (h i) I →
      Gap (R i) d (U i) (V i) → Apart L (R i) (r i) d J I →
      Apart L (R i) (r i) (d/2) ((U i).apply P ρ (r i) J) ((V i).apply P ρ (r i) I) := by
  let S := fun i => {p : Drive × Drive × ℝ | Ball L (R i) (r i) (h i) p.1 ∧
    Ball L (R i) (r i) (h i) p.2.1 ∧ Gap (R i) p.2.2 (U i) (V i) ∧
    Apart L (R i) (r i) p.2.2 p.1 p.2.1}
  have hp := across_fst l S
  have hm := across_mem l S
  have hh := (H.comp hp).compare (G.comp hp) (J := fun p : ι × Drive × Drive × ℝ => p.2.1) (I := fun p : ι × Drive × Drive × ℝ => p.2.2.1)
    (d := fun p : ι × Drive × Drive × ℝ => p.2.2.2) (hm.mono fun _ h => h.1) (hm.mono fun _ h => h.2.1)
    (hm.mono fun _ h => h.2.2.1) (hm.mono fun _ h => h.2.2.2)
  exact (across_iff.mp (hh.half (hm.mono fun _ h => h.2.2.1.nn))).mono
    fun _ hi J I d hJ hI hg ha => hi (J,I,d) ⟨hJ,hI,hg,ha⟩

theorem shrinks :
    ∀ᶠ i in l, Shrinks L (R i) (r i) (h i) ((U i).apply P ρ (r i)) := by
  filter_upwards [H.maps,H.uniform H,H.gauge,H.zoom.hnn,H.zoom.nonneg] with i hi hh hg hn hr
  exact ⟨hg,hn,hi,fun J I d hj hk ha => hh J I d hj hk (Gap.refl _ hr (ha.nonneg hg)) ha⟩

theorem ball : ∀ᶠ i in l, Ball L (R i) (r i) (h i) ((U i).input P ρ (r i)) :=
  H.shrinks.mono fun _ hi => hi.fixed.1

theorem fixed :
    ∀ᶠ i in l, (run P ρ r U i).push P ρ (r i) = (run P ρ r U i).J :=
  H.shrinks.mono fun _ hi => hi.fixed.2

theorem admissible : Admissible l P A L ρ R r h (run P ρ r U) := H.attached H.ball

theorem apart (G : Given l P A L ρ R r h V) (hg : ∀ᶠ i in l, Gap (R i) (d i) (U i) (V i)) :
    ∀ᶠ i in l, Apart L (R i) (r i) (d i) ((U i).input P ρ (r i)) ((V i).input P ρ (r i)) := by
  filter_upwards [H.uniform G,H.shrinks,G.shrinks,hg,H.zoom.nonneg] with i hi hu hv hh hr
  apply Apart.fixed hu.fixed.1 hv.fixed.1 hu.weight hh.nn
  intro e he ha
  have hh' : Gap (R i) e (U i) (V i) :=
    ⟨hh.nn.trans he,hh.sigma.trans he,fun n => (hh.peaks n).trans (mul_le_mul_of_nonneg_left he hr)⟩
  have ht := hi _ _ _ hu.fixed.1 hv.fixed.1 hh' ha
  rwa [hu.fixed.2,hv.fixed.2] at ht

theorem paired (G : Given l P A L ρ R r h V) (hg : ∀ᶠ i in l, Gap (R i) (d i) (U i) (V i)) :
    Compared l P A L ρ R r h d d (run P ρ r U) (run P ρ r V) :=
  H.compare G H.ball G.ball hg (H.apart G hg)

end Given
end KineticCanards.Circuit
