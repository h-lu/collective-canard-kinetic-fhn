module
public import Solution.InnerWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Transmitting the matched scalar estimate back to the velocity on a smaller interval. -/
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

namespace Core
open Speed.Seam
variable {a a' c : ℝ} {D u v : ι → ℝ}


theorem transmit {N r w d f g : ι → ℝ} {Z W : ι → Patch}
    (hp : Patch.Pair l a c N r d Z W) (he : a < a')
    (hu : Patch.Control l a s N d w f g Z W) (ht : Twin l d f g (fun i => w i/r i)) :
    Twin (Whole l a') (axes d) (Seam.values fun i => (Z i).Y)
      (Seam.values fun i => (W i).Y) (axes w) := by
  obtain ⟨F,G,hf,hg,hF⟩ := hu.loads
  have hh := ((ht.const_mul s).comp (across_fst l (fun _ => Ioo a 1))).mul hp.unit
  have hw : (fun p => w p.1/r p.1*Seam.rate N r p) =O[Inner l a] width N w := by
    apply IsBigO.by_pos
    apply across_iff.mpr
    filter_upwards [hu.size,hp.first.positive,hp.first.family.windows] with i hi hr hn
    intro t h
    change 0 ≤ w i/r i*(r i*√(N i)) ∧ w i/r i*(r i*√(N i)) ≤ w i*(√(N i)+drag (N i) t)
    rw [← mul_assoc,div_mul_cancel₀ _ hr.ne']
    exact ⟨by positivity,mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (hn.dr (Ioo_subset_Icc_self h))) hi⟩
  exact hp.first.family.twin hp.second.family he hp.step hu.size hp.damper.diff
    hf hg hu.initial (hF.sub (hh.trans hw))

theorem quotient (S : Zoom l R r h) (w : ι → ℝ) :
    (fun i => row (weight r w) i/row r i) =ᶠ[rows l] row w :=
  ((rows_fst l).eventually S.rp).mono fun _ h => mul_div_cancel_left₀ _ h.ne'

def Sources (l : Filter ι) (P : Physical K b Rm) (ρ : ℝ) (R r d w : ι → ℝ)
    (X Y : ι → Tape) (a : ℝ) (U V : ι × ℕ → ℝ) :=
  ∀ j : Stage, j.rising = true → sourceBound l P ρ R r d w X Y j a U V

namespace Study
variable (H : Study l P A L ρ R r h d D X Y)
include H
variable {U V : ι × ℕ → ℝ}

theorem control (hj : j.rising = true) (ha : a ∈ Ioo (3/4:ℝ) 1) (hs : Size l r D w)
    (hb : Sources l P ρ R r d w X Y a U V) :
    Patch.Control (rows l) a j.sign (N R r) (row d) (row (weight r w))
      (target P ρ r X U) (target P ρ r Y V) (patch P ρ r X j) (patch P ρ r Y j) := by
  have hm : Band a := ⟨ha.1.le,ha.2⟩
  exact ⟨((rows_fst l).eventually (H.left.zoom.rnn.and hs.nn)).mono fun _ h =>
    mul_nonneg h.1 h.2,H.boundary hj ha hs.boundary,
    force P ρ r X j U,force P ρ r Y j V,fits H.fst hj hm U,fits H.snd hj hm V,
    H.load_bound hj hm hs (hb j hj)⟩

theorem match_target (ha : a ∈ Ioo (3/4:ℝ) 1) (hs : Size l r D w)
    (hb : Sources l P ρ R r d w X Y a U V) :
    Twin (rows l) (row d) (target P ρ r X U) (target P ρ r Y V) (row w) := by
  obtain ⟨_,hp,hq⟩ := both H.toCompared (a := a) ⟨ha.1.le,ha.2⟩
  exact (Patch.Pair.matching hp hq ha.2 (H.control (j := uR) rfl ha hs hb)
    (H.control (j := uL) rfl ha hs hb) (meet H.fst) (meet H.snd)).rhs (quotient H.left.zoom _)

theorem improve (hj : j.rising = true) (ha : a ∈ Ioo (3/4:ℝ) 1) (he : a < a')
    (hs : Size l r D w) (hb : Sources l P ρ R r d w X Y a U V) :
    Estimate l d j a' (corrected P ρ r X) (corrected P ρ r Y) (base (weight r w)) := by
  obtain ⟨c,hc,hh⟩ := pair_exists H.toCompared hj (a := a) ⟨ha.1.le,ha.2⟩
  have hp := transmit (hh c ⟨hc,le_rfl⟩) he (H.control hj ha hs hb)
    ((H.match_target ha hs hb).rhs (quotient H.left.zoom _).symm)
  have hu : Tendsto id (near l a') (Whole (rows l) a') :=
    across_map (near_rows l a') ((mem l _).mono fun _ h => Ioo_subset_Icc_self h)
  exact hp.comp hu
end Study
end Core
end KineticCanards.Circuit
