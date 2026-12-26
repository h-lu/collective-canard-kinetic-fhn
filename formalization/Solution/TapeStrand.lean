module
public import Solution.TapeScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform clock bounds and recovery damping for fitted excursions. -/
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

namespace Admissible
variable (H : Admissible l P A L ρ R r h X)
include H


theorem clock_pos : ∀ᶠ p in zone l, 0 < Response.clock (slices P ρ r X) p :=
  zone_iff.mpr (H.stages.mono fun _ h m _ ht => (h m).pos ht)

theorem upper : ∀ᶠ i in l, Limited ((X i).pace P ρ (r i)) := by
  obtain ⟨C,hc,hh⟩ := H.self.times.fst.positive_bound (H.nominal_pos.mono fun _ h => h.le)
  filter_upwards [zone_iff.mp hh,zone_iff.mp H.times,H.zoom.pos] with i hi ht hr
  exact ⟨C*(2*R i/(r i)^2),by positivity,fun m s hs => (hi m s hs).trans
    (mul_le_mul_of_nonneg_left (ht m s hs).2 hc.le)⟩

theorem lower : ∀ᶠ i in l, Long ((X i).pace P ρ (r i)) := by
  obtain ⟨C,hc,hh⟩ := H.self.times.left.positive_bound (H.clock_pos.mono fun _ h => h.le)
  filter_upwards [zone_iff.mp hh,zone_iff.mp H.times,H.zoom.pos,H.zoom.rp,H.zoom.np]
    with i hi ht hp hr hn
  refine ⟨(R i/count R r i)/(r i)^2/C,by positivity,fun m s hs => (div_le_iff₀ hc).mpr ?_⟩
  rw [mul_comm]
  exact (ht m s hs).1.trans ((le_abs_self _).trans (hi m s hs))

theorem good : Good l K b (slices P ρ r X) := by
  obtain ⟨C,hc,hh⟩ := H.self.mean.fst.fixed_bound
  refine ⟨⟨P.strong,by constructor <;> linarith [P.coupling.1,P.coupling.2]⟩,?_,H.zoom.rp,H.lower,?_,
    H.self.mean.fst⟩
  · filter_upwards [H.stages,H.travel,H.upper,zone_iff.mp hh,H.zoom.le,H.zoom.hsmall,
      H.zoom.rp] with i hs ht hu hi hr hh hp
    exact ⟨⟨hp.le,hr.trans hh⟩,fun m => (hs m).continuous,fun m => (ht.2 m).cont,
      fun m _ h => (hs m).pos h,hu,⟨C,hc.le,hi⟩⟩
  exact (IsBigO.by_abs (H.data.mono fun _ h => (h 0).small)).trans_tendsto H.zoom.limit

theorem strand : Strand l K b (slices P ρ r X) (speed P ρ r X) (primary R r) R := by
  refine ⟨H.good,H.travel,H.primary_weight,H.self.velocity.fst,H.zoom.vanishes,
    H.zoom.radius.mono (fun _ h => h.1),H.heights.mono (fun _ h => h.1),
    (H.self.times.fst.mul (isBigO_refl ..)).trans H.nominal_load,?_⟩
  obtain ⟨C,hc,hh⟩ := H.self.times.left.positive_bound (H.clock_pos.mono fun _ h => h.le)
  refine ⟨1/C,by positivity,?_⟩
  filter_upwards [zone_iff.mp hh,H.zoom.pos,H.zoom.rp,H.zoom.np] with i hi hp hr hn
  intro m hm t ht
  have hs : t ∈ seg := ⟨ht.1,by linarith [ht.2]⟩
  have hu := (le_abs_self _).trans (hi m t hs)
  rw [time_id,show side (i,m,t).2.1 = uR from ite_eq_left hm,div_le_iff₀ (sq_pos_of_pos hr)] at hu
  have he := (slow_first hp hn ht).trans hu
  rw [one_div,inv_mul_le_iff₀ hc,← mul_assoc]
  exact he
end Admissible
end KineticCanards.Circuit
