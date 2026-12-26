module
public import Solution.InnerPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform order rules on the inner segments at fixed noise. -/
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


abbrev Estimate (l : Filter ι) (d : ι → ℝ) (j : Stage) (a : ℝ) {E : Type*}
    [NormedAddCommGroup E] (U V : Zone ι → E) (w : Spot ι → ℝ) :=
  Twin (near l a) (base d) (scan j U) (scan j V) w

theorem bO {x y : ι → ℝ} (h : x =O[l] y) (a : ℝ) :
    base x =O[near l a] base y := h.comp_tendsto (near_fst l a)
theorem bB {x : ι → ℝ} (h : x =O[l] fun _ => (1:ℝ)) (a : ℝ) :
    base x =O[near l a] fun _ => (1:ℝ) := h.comp_tendsto (near_fst l a)

theorem base_mul {x y z : ι → ℝ} (h : (fun i => x i*y i) =O[l] z) (a : ℝ) :
    (fun p => base x p*base y p) =O[near l a] base z := h.comp_tendsto (near_fst l a)

theorem ε_r (S : Zoom l R r h) : ε r =O[l] r := by
  unfold ε
  simpa only [sq] using S.rb.mul_const_order (isBigO_refl r l)
theorem ε_one (S : Zoom l R r h) : ε r =O[l] fun _ => (1:ℝ) := (ε_r S).trans S.rb

theorem ε_div {U V : Zone ι → ℝ} (S : Zoom l R r h) (a : ℝ)
    (hh : Estimate l d j a U V (base (ε r))) :
    Estimate l d j a (fun p => U p/r p.1^2) (fun p => V p/r p.1^2) (fun _ => 1) := by
  have hp : ∀ᶠ p in near l a, base (ε r) p ≠ 0 :=
    ((near_fst l a).eventually S.rp).mono fun _ h => (sq_pos_of_pos h).ne'
  exact (hh.div (Twin.self _) (isBigO_refl ..) (isBigO_refl ..) hp).rhs
    (hp.mono fun _ h => div_self h)

theorem ε_div' {U V : Zone ι → ℝ} (S : Zoom l R r h)
    (hh : Estimate l d j a U V (fun p => base r p^4)) :
    Estimate l d j a (fun p => U p/r p.1^2) (fun p => V p/r p.1^2) (base (ε r)) := by
  have hp : ∀ᶠ p in near l a, base (ε r) p ≠ 0 :=
    ((near_fst l a).eventually S.rp).mono fun _ h => (sq_pos_of_pos h).ne'
  refine (hh.div (Twin.self _) (isBigO_refl ..) (isBigO_refl ..) hp).rhs ?_
  filter_upwards [hp] with p hx
  rw [div_eq_iff hx]
  change r p.1.1^4 = r p.1.1^2*r p.1.1^2
  ring

namespace Study
variable (H : Study l P A L ρ R r h d D X Y)
include H

theorem dp : ∀ᶠ i in l, 0 < D i := H.diffusion.mono fun _ h => h.2.2
theorem db : D =O[l] fun _ => (1:ℝ) := by
  have hh := H.noise.fst.pow 2
  simp only [one_pow] at hh
  exact hh.congr' (H.diffusion.mono fun _ hi => hi.1) .rfl

theorem noise_sq (j : Stage) (_ha : Band a) :
    Estimate l d j a (noiseSq X) (noiseSq Y) (base D) := by
  have hh := (near_fst l a).eventually H.diffusion
  exact (Twin.self (base D)).congr (hh.mono fun _ hi => hi.1.symm)
    (hh.mono fun _ hi => hi.2.1.symm)

theorem pt (j : Stage) (ha : Band a) :
    Estimate l d j a (pointAt P ρ r X) (pointAt P ρ r Y) (fun _ => 1) :=
  H.point.comp (near_site l j ha)

theorem tmp (j : Stage) (ha : Band a) :
    Estimate l d j a (temp P ρ r X) (temp P ρ r Y) (fun _ => 1) :=
  H.temperature.comp (near_site l j ha)

theorem vel_bdd (hj : j.rising = true) (ha : Band a) :
    Estimate l d j a (vel P ρ r X) (vel P ρ r Y) (fun _ => 1) :=
  ε_div H.left.zoom a ((H.velocity.comp (near_site l j ha)).rhs
    (Eventually.of_forall fun p => (site_size (R := R) (r := r) (L := L) hj p).1))

theorem lag_bdd (hj : j.rising = true) (ha : Band a) :
    Estimate l d j a (normLag P ρ r X) (normLag P ρ r Y) (fun _ => 1) :=
  ε_div H.left.zoom a ((H.accelerating.lag_bounds.1.comp (near_site l j ha)).rhs
    (Eventually.of_forall fun p => (site_size (R := R) (r := r) (L := L) hj p).1))

theorem heat_bdd (hj : j.rising = true) (ha : Band a) :
    Estimate l d j a (normHeat P ρ r X) (normHeat P ρ r Y) (fun _ => 1) :=
  ε_div H.left.zoom a ((H.accelerating.dot_two.comp (near_site l j ha)).rhs
    (Eventually.of_forall fun p => (site_size (R := R) (r := r) (L := L) hj p).1))

theorem misses_order (hj : j.rising = true) (ha : Band a) :
    Estimate l d j a (misses P ρ r X) (misses P ρ r Y) (base r) := by
  have hh := (H.misses_rise hj).comp (p := shift j)
    (show Tendsto (shift j) (near l a) (line (rows l)) from
      across_map (near_rows l a) ((mem l _).mono fun _ h =>
        j.root_mem (ha.closed (Ioo_subset_Icc_self h))))
  refine hh.trans ?_
  simp only [shift,coord_root]
  exact (H.coupled.rising hj).edge_size.comp_tendsto (near_up l ha)

end Study
end Core
end KineticCanards.Circuit
