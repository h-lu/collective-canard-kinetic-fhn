module
public import Solution.DriveRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform shrinkage of the induced forcing in the normalized velocity equations. -/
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


theorem Admissible.gauge (H : Admissible l P A L ρ R r h X) :
    ∀ᶠ i in l, Gauge L (R i) (r i) := (H.scales.and H.zoom.radius).mono fun _ hi =>
  gauge_scales hi.1 hi.2.1.2
theorem Admissible.weight_pos (H : Admissible l P A L ρ R r h X) :
    ∀ᶠ p in marks l, 0 < weight L R r p :=
  ((mark_fst l).eventually H.gauge |>.and (mark_mem l)).mono fun _ h => h.1.pos _ h.2

theorem Admissible.load_size (H : Admissible l P A L ρ R r h X) :
    (fun p => secondary L R r (physical p)/(tag r p)^4) =O[marks l] weight L R r := by
  apply IsBigO.by_le two_pos.le
  filter_upwards [(mark_fst l).eventually H.zoom.radius,(mark_fst l).eventually H.zoom.rp,
    (mark_fst l).eventually H.scales,mark_mem l] with p hi hr hs ht
  have hh := p.2.2.1.load_bounds hs hi.1.2 ht
  simp only [physical,secondary,tag,weight₂,idx_side,coord_back _ ht,mul_div_cancel_left₀ _
    (pow_pos hr 4).ne']
  exact (abs_of_pos (zero_lt_one.trans_le (hh.1.trans hh.2.1))).trans_le hh.2.2

theorem Compared.factors (H : Compared l P A L ρ R r h d q X Y) :
    Twin (marks l) (tag d) (Circuit.factors P ρ r X) (Circuit.factors P ρ r Y) (weight L R r) := by
  have hh := H.accelerating.load.comp (physical_map l)
  have ht := (Twin.self (tag r) (d := tag d) (l := marks l)).pow 4
  have hn : ∀ᶠ p in marks l, tag r p^4 ≠ 0 :=
    ((mark_fst l).eventually H.left.zoom.rp).mono fun _ h => (pow_pos h _).ne'
  exact (((hh.div ht (isBigO_refl ..) (isBigO_refl ..) hn).trans H.left.load_size).congr
    (factors_eq ..) (factors_eq ..))

theorem Compared.shrink (H : Compared l P A L ρ R r h d q X Y) :
    (fun p => pushed P ρ r X p-pushed P ρ r Y p) =O[marks l]
      fun p => tag h p*(tag d p*weight L R r p) := by
  have hs := H.left.sigma_bound
  have ht := H.right.sigma_bound
  have h₁ := (hs.add ht).mul H.amplitude
  have h₂ := hs.right_order (hs.trans H.left.zoom.hb)
  have he := (h₁.comp_tendsto (mark_fst l)).mul H.factors.snd
  have hf := (h₂.comp_tendsto (mark_fst l)).mul H.factors.diff
  refine ((he.congr (fun _ => rfl) (fun _ => mul_assoc ..)).add
    (hf.congr (fun _ => rfl) (fun _ => congrArg (_ * ·) (mul_comm ..)))).congr ?_ (fun _ => rfl)
  intro p
  simp only [Function.comp_apply,pushed,read,Tape.push,Circuit.factors]
  ring

theorem Admissible.maps (H : Admissible l P A L ρ R r h X) :
    ∀ᶠ i in l, Ball L (R i) (r i) (h i) ((X i).push P ρ (r i)) := by
  have hh := H.sigma_bound.pow 2
  have hu : pushed P ρ r X =O[marks l] fun p => tag h p*(tag h p*weight L R r p) :=
    ((hh.comp_tendsto (mark_fst l)).mul H.self.factors.fst).congr
      (fun p => rfl) (fun p => by simp only [Function.comp_apply,tag,sq,mul_assoc])
  have hn : ∀ᶠ p in marks l, 0 ≤ tag h p*weight L R r p :=
    ((mark_fst l).eventually H.zoom.hnn |>.and H.weight_pos).mono fun _ h => mul_nonneg h.1 h.2.le
  have he := absorb_order hu (H.zoom.limit.comp (mark_fst l)) hn
  filter_upwards [H.cont,marks_iff.mp he,marks_iff.mp hn] with i hc hi hp
  refine ⟨hc,fun n j t ht => (hi n j t ht).trans (half_le_self (hp n j t ht)),?_⟩
  intro n j t ht
  simp [Tape.push,Tape.factor,ht]
end KineticCanards.Circuit
