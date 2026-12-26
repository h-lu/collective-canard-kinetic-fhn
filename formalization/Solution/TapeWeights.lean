module
public import Solution.TapeFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Gluing the speed and acceleration weights at the four joins. -/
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


theorem primary_glue (R r : ι → ℝ) (i : ι) : glued (series (primary R r) i) := by
  apply glued_iff.mpr
  intro n
  simp [series,primary,weight₁,size₁,Stage.coord,Stage.root,rising,Speed.mass]

theorem secondary_glue (L : ℝ) (R r : ι → ℝ) (i : ι) :
    glued (series (secondary L R r) i) := by
  apply glued_iff.mpr
  intro n
  simp [series,secondary,weight₂,size₂,Stage.coord,Stage.root,rising,Speed.mass,Leg.upLoad,Leg.downLoad,layer]

theorem signal_weight {f c : Signal ℝ} (hl : Long f) (hg : glued f) (hf : ∀ i, Gentle (c i) (f i)) :
    Tests.Weight c f := by
  refine ⟨hl,hg,fun i => (hf i).cont,?_⟩
  intro i t ht
  obtain ⟨v,hv,he⟩ := (hf i).slow t ht
  exact ⟨v,hv,by linarith [abs_nonneg v]⟩

theorem square_weight {f c : Signal ℝ} (hl : Long f) (hg : glued f) (hf : ∀ i, Gentle (c i) (f i)) :
    Tests.Weight c (fun i t => f i t*f i t) := by
  obtain ⟨B,hb,h⟩ := hl
  refine ⟨⟨B*B,by positivity,fun i t ht => mul_self_le_mul_self hb.le (h i t ht)⟩,
    fun i => congrArg₂ (· * ·) (hg i) (hg i),fun i => (hf i).cont.mul (hf i).cont,?_⟩
  intro i t ht
  obtain ⟨v,hv,he⟩ := (hf i).slow t ht
  have hp := (hf i).pos t (Ioo_subset_Icc_self ht)
  refine ⟨_,hv.mul hv,?_⟩
  rw [mul_comm (f i t) v,← two_mul,abs_mul,abs_of_pos two_pos,abs_mul,abs_of_pos hp]
  linarith [mul_le_mul_of_nonneg_right he hp.le]

namespace Admissible
variable (H : Admissible l P A L ρ R r h X)
include H

theorem scales : ∀ᶠ i in l, Scales L (R i) (count R r i) (relax L) :=
  H.zoom.scales H.room.large

theorem heights : ∀ᶠ p in zone l, (r p.1)^2 ≤ primary R r p ∧
    primary R r p ≤ (r p.1)^2+(R p.1)^2 ∧ primary R r p^2 ≤ 4*secondary L R r p := by
  filter_upwards [(initial l).eventually H.scales,(initial l).eventually H.zoom.rp,
    (initial l).eventually H.zoom.radius,here l] with p hs hr hi ht
  exact (side p.2.1).sizes hs hr hi.1.2 ht

theorem primary_long : ∀ᶠ i in l, Long (series (primary R r) i) := by
  filter_upwards [H.zoom.rp,zone_iff.mp H.heights] with i hr hh
  exact ⟨_,sq_pos_of_pos hr,fun j s hs => (hh j s hs).1⟩

theorem secondary_long : ∀ᶠ i in l, Long (series (secondary L R r) i) := by
  filter_upwards [H.zoom.rp,zone_iff.mp H.heights] with i hr hh
  refine ⟨(r i)^4/4,by positivity,fun j s hs => ?_⟩
  obtain ⟨h₁,_,h₂⟩ := hh j s hs
  unfold series
  linarith [pow_le_pow_left₀ (sq_nonneg _) h₁ 2]

theorem primary_weight : Weighted l (slices P ρ r X) (primary R r) := by
  filter_upwards [H.stages,H.primary_long] with i hi hl
  exact signal_weight hl (primary_glue R r i) fun m => (hi m).first

theorem secondary_weight : Weighted l (slices P ρ r X) (secondary L R r) := by
  filter_upwards [H.stages,H.secondary_long] with i hi hl
  exact signal_weight hl (secondary_glue L R r i) fun m => (hi m).second

theorem squared_weight : Weighted l (slices P ρ r X) (fun p => primary R r p*primary R r p) := by
  filter_upwards [H.stages,H.primary_long] with i hi hl
  exact square_weight hl (primary_glue R r i) fun m => (hi m).first
end Admissible
end KineticCanards.Circuit
