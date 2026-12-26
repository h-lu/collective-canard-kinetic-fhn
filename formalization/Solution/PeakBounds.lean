module
public import Solution.PeakOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Extraction of phase-uniform and two-history bounds with a common upper constant. -/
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

namespace Fit
variable {B C M : ℝ}

theorem majorant {f g : ι → ℝ} (h : f =O[l] g) (hg : ∀ᶠ i in l, 0 ≤ g i) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in l, |f i| ≤ C*g i := by
  obtain ⟨C,_,hh⟩ := h.positive_bound hg
  exact (eventually_ge_atTop C).mono fun _ he => (hh.and hg).mono fun _ hi =>
    hi.1.trans (mul_le_mul_of_nonneg_right he hi.2)

structure Changes (P : Physical K b Rm) (ρ r R C d : ℝ) (U V : Peaks) : Prop where
  drift : |U.drift P ρ r-V.drift P ρ r| ≤ C*d
  miss : |U.miss P ρ r-V.miss P ρ r| ≤ C*(R*r*d)
  residual : |U.residual P ρ r-V.residual P ρ r| ≤ C*(R*r*d)
  nearby : (U.current P ρ r).Nearby (V.current P ρ r) (C*d)

theorem Paired.changes (H : Paired l P A L ρ R r h d U V) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in l, Changes P ρ (r i) (R i) C (d i) (U i) (V i) := by
  have hn : ∀ᶠ i in l, 0 ≤ R i*r i*d i :=
    (H.left.zoom.nonneg.and (H.left.zoom.rnn.and H.nn)).mono fun _ h =>
      mul_nonneg (mul_nonneg h.1 h.2.1) h.2.2
  obtain ⟨B,_,hh⟩ := H.nearby
  filter_upwards [majorant H.drift.gap H.nn,majorant H.small.diff hn,majorant H.residual.diff hn,
    eventually_ge_atTop B] with C hd hm hr hc
  filter_upwards [hd,hm,hr,hh,H.right.consistent.laps,H.nn] with i hv hw hx hy hz hi
  exact ⟨hv,hw,hx,hy.enlarge (hz 0) (mul_le_mul_of_nonneg_right hc hi)⟩

theorem Paired.sharp (H : Paired l P A L ρ R r h d U V) (he : ∀ᶠ i in l, (U i).σ = (V i).σ) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in l,
      |(U i).remainder P ρ (r i)-(V i).remainder P ρ (r i)| ≤ C*(r i*d i) :=
  majorant (H.remainder he) ((H.left.zoom.rnn.and H.nn).mono fun _ h => mul_nonneg h.1 h.2)

namespace AtScale
variable (H : AtScale l P A L ρ R r h U)
include H

theorem near :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in l, ∀ j, ∀ s ∈ seg,
      W₂ (((U i).current P ρ (r i)).μ j s)
        (referenceLaw P.strong (U i).σ (Tilt.fold K ((U i).σ^2))) ≤ C*R i := by
  filter_upwards [majorant (H.admissible.near H.positive)
    ((initial l).eventually H.zoom.nonneg)] with C hc
  filter_upwards [zone_iff.mp hc,H.admissible.fold] with i hi hf
  intro j s hs
  have hh := (le_abs_self _).trans (hi (idx j 0) s hs)
  change P.xf (U i).σ = Tilt.fold K ((U i).σ^2) at hf
  rw [← hf]
  exact hh

theorem rise (hj : j.rising = true) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in l, ∀ s ∈ seg,
      W₂ (((U i).current P ρ (r i)).μ j s)
        (referenceLaw P.strong (U i).σ (x (((U i).current P ρ (r i)).μ j s))) ≤
          C*((U i).σ*r i) := by
  have hn : ∀ᶠ p in line (rows l), 0 ≤ (U p.1.1).σ*r p.1.1 :=
    ((rows_fst l).comp (line_fst _)).eventually <|
      (H.positive.and H.zoom.rp).mono fun _ h => (mul_pos h.1 h.2).le
  filter_upwards [majorant (H.admissible.rising H.positive H.scale hj) hn] with C hc
  filter_upwards [rows_iff.mp (across_iff.mp hc),zone_iff.mp H.admissible.means] with i hi hm
  intro s hs
  have he : x (((U i).current P ρ (r i)).μ j s) =
      stateX (slices P ρ r (run P ρ r U)) (i,idx j 0,s) := (hm _ _ hs).1
  rw [he]
  exact (le_abs_self _).trans (hi 0 s hs)

theorem error :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in l, |(U i).miss P ρ (r i)| ≤
      C*r i^2*|log (r i^2)|/R i := by
  have hn : ∀ᶠ i in l, 0 ≤ R i*loss R r i :=
    (H.zoom.nonneg.and (loss_pos H.zoom)).mono fun _ h => mul_nonneg h.1 h.2.le
  obtain ⟨B,hb,hh⟩ := H.self.miss.fst.positive_bound hn
  filter_upwards [eventually_ge_atTop (2*B)] with C hc
  filter_upwards [H.zoom.pos,hh,loss_upper H.zoom] with i hi he hu
  rw [le_div_iff₀ hi]
  refine (mul_le_mul_of_nonneg_right he hi.le).trans ?_
  calc
    _ = B*(R i^2*loss R r i) := by ring
    _ ≤ B*(2*r i^2*|log (r i^2)|) := mul_le_mul_of_nonneg_left hu hb.le
    _ = 2*B*r i^2*|log (r i^2)| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (abs_nonneg _)

end AtScale
end Fit
end KineticCanards.Circuit
