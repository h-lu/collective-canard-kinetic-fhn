module
public import Solution.InnerBootstrap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Comparison with the temperature at the crossing, linear in distance from the fold. -/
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


theorem ramp_single {F f : ι × ℕ → ℝ → ℝ} {z : ι × ℕ → ℝ} (ha : Band a)
    (hf : ∀ᶠ i in rows l, Gradient (F i) (f i))
    (hb : Seam.values f =O[near l a] axes z) :
    (fun p => F p.1 p.2-F p.1 1) =O[near l a] fun p => z p.1*(1-p.2) := by
  obtain ⟨C,hc,hh⟩ := hb.exists_pos
  refine isBigO_iff.mpr ⟨C,across_iff.mpr ?_⟩
  filter_upwards [hf,across_iff.mp hh.bound] with i hi hu
  intro t ht
  have ht' := ha.mem ht
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (F i) (f i) ht.2
    (hi.cont.mono (Icc_subset_Icc_left ht'.1.le))
    (fun t ht => hi.slope t ⟨ht'.1.trans ht.1,ht.2⟩)
  have he' := (eq_div_iff (sub_pos.mpr ht.2).ne').mp he
  change ‖F i t-F i 1‖ ≤ C*‖z i*(1-t)‖
  rw [norm_sub_rev,← he',norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu s ⟨ht.1.trans hs.1,hs.2⟩) (norm_nonneg _)

theorem ramp {F G f g : ι × ℕ → ℝ → ℝ} (ha : Band a)
    (hf : ∀ᶠ i in rows l, Gradient (F i) (f i))
    (hg : ∀ᶠ i in rows l, Gradient (G i) (g i))
    (hb : Twin (near l a) (base d) (Seam.values f) (Seam.values g) (base R)) :
    Twin (near l a) (base d) (fun p => F p.1 p.2-F p.1 1)
      (fun p => G p.1 p.2-G p.1 1) (height R) := by
  refine ⟨ramp_single (z := row R) ha hf hb.fst,ramp_single (z := row R) ha hg hb.snd,?_⟩
  have hh := ramp_single (z := fun i => R i.1*d i.1) (F := fun i t => F i t-G i t)
    (f := fun i t => f i t-g i t) ha ((hf.and hg).mono fun _ h => h.1.sub h.2) hb.diff
  exact hh.congr (fun _ => by ring) (fun _ => by unfold height base; ring)

theorem tc_eq (H : Admissible l P A L ρ R r h X) (hj : j.rising = true) :
    ∀ᶠ i in rows l, wrap j (temp P ρ r X) i 1 = crossing P ρ r X i := by
  filter_upwards [glued_step H.heat] with i hi
  cases j with
  | dL | dR => contradiction
  | uL => exact hi.1
  | uR => simp [wrap,site,place,shift,Stage.root,crossing,atStep]

def deltaT (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (j : Stage) (p : Spot ι) :=
  scan j (temp P ρ r X) p-crossing P ρ r X p.1

theorem near_t (H : Compared l P A L ρ R r h d q X Y) (hj : j.rising = true) (ha : Band a) :
    Twin (near l a) (base d) (deltaT P ρ r X j) (deltaT P ρ r Y j) (height R) := by
  have hh := ((H.times.toTwin.mul H.accelerating.dot_two).trans H.left.nominal_load).comp
    (near_site l j ha)
  have hE := ramp (R := R) (d := d) ha (orient H.left.heat j) (orient H.right.heat j)
    (hh.mul_const j.dir)
  exact hE.congr (((near_rows l a).eventually (tc_eq H.left hj)).mono
    fun _ hi => congrArg (_ - ·) hi) (((near_rows l a).eventually (tc_eq H.right hj)).mono
    fun _ hi => congrArg (_ - ·) hi)
end Core
end KineticCanards.Circuit
