module
public import Solution.BoundaryClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A common integrable bound for the two rising velocity errors. -/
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


theorem edge_le {N r R : ℝ} (H : Scales L R N (relax L)) (hr : 0 < r) (he : r*√N = R)
    (hj : j.rising = true) (hs : s ∈ seg) :
    |slowPace j R N s*Speed.error (relax L) N R (j.coord s)| ≤
      2*(1+(relax L)⁻¹)*(slowPace (opposite j) R N s+R*r) := by
  have ht := j.coord_mem hs
  have hh := H.den_pos ht
  have hk := H.rate
  have hp := H.pos
  have hu : R*kernel N (j.coord s) ≤ r := by
    rw [kernel,mul_one_div,div_le_iff₀ hh]
    exact he.ge.trans (mul_le_mul_of_nonneg_left (H.den ht) hr.le)
  have hs₀ : 0 < slowPace j R N s := div_pos (by positivity) (divisor_pos _ H.np hs)
  have hs₁ := (slow_bounds j hp (by linarith [H.long] : 1 ≤ N) hs).2
  have hm := layer_cost hk H.np hp hj hs
  have hl := (H.layer_bounds ht).1
  have hg : 0 < kernel N (j.coord s) := one_div_pos.mpr hh
  rw [Speed.error,abs_of_pos (by positivity),mul_add]
  linarith only [hm,mul_le_mul_of_nonneg_left hu hs₀.le,mul_le_mul_of_nonneg_right hs₁ hr.le,
    show 0 ≤ (relax L)⁻¹*(R*r) by positivity]

theorem edge_order (S : Zoom l R r h) (hl : 4 ≤ L) (hj : j.rising = true) :
    (fun p => fluxLine (slow j R r) p*edge L R r (p.1,j.coord p.2)) =O[line l]
      fluxLine (wall j R r) := by
  have hu : 0 < relax L := by
    have : 0 < L := by linarith
    unfold relax strength
    positivity
  apply IsBigO.by_le (C := 2*(1+(relax L)⁻¹)) (by positivity)
  filter_upwards [(line_fst l).eventually (S.scales hl),(line_fst l).eventually S.rp,
    (line_fst l).eventually S.scale,line_mem l] with p hs hr he ht
  exact edge_le hs hr he hj ht

theorem wall_major (S : Zoom l R r h) (j : Stage) :
    (fun p => R p.1*r p.1) =O[line l] fluxLine (wall j R r) := by
  apply IsBigO.by_pos
  filter_upwards [(line_fst l).eventually S.pos,(line_fst l).eventually S.rp,
    (line_fst l).eventually S.np,line_mem l] with p hr ht hn hs
  exact ⟨(mul_pos hr ht).le,le_add_of_nonneg_left
    (div_nonneg (by positivity) (divisor_pos _ hn hs).le)⟩

def misses (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  speed P ρ r X p/(r p.1)^2-P.B b (pointAt P ρ r X p)

theorem Admissible.misses_eq (H : Admissible l P A L ρ R r h X) (hj : j.rising = true) :
    let Z := legs P (blocks X) (fitted P ρ (row r) (blocks X)) j
    (fun p => up P (row r) Z (p.1,j.coord p.2)-atLine Z (Leg.ref P) (p.1,j.coord p.2))
      =ᶠ[line (rows l)] alongStep j (misses P ρ r X) := by
  filter_upwards [((rows_fst l).comp (line_fst _)).eventually H.zoom.rp] with p hp
  simp only [misses,pointAt,speed,zed,readAt,alongStep,atStep,fluxLine,Tape.speed,Tape.height,
    Tape.leg_idx,idx_side,Leg.rate,pm,hj,↓reduceIte,one_mul,Leg.velocity,Leg.sqVelocity]
  simp only [Function.comp_apply] at hp
  rw [mul_div_cancel_left₀ _ (sq_pos_of_pos hp).ne']
  rfl

theorem Compared.misses_rise (H : Compared l P A L ρ R r h d q X Y) (hj : j.rising = true) :
    Twin (line (rows l)) (axes (row d)) (alongStep j (misses P ρ r X))
      (alongStep j (misses P ρ r Y)) (fun p => edge L (row R) (row r) (p.1,j.coord p.2)) :=
  (((H.coupled.rising hj).track H.change.order).comp (line_coord j _)).congr
    (H.left.misses_eq hj) (H.right.misses_eq hj)

theorem Compared.delay_rise (H : Compared l P A L ρ R r h d q X Y) (hj : j.rising = true) :
    Twin (line (rows l)) (axes (row d))
      (alongStep j (fun p => Response.clock (slices P ρ r X) p*(r p.1)^2*misses P ρ r X p))
      (alongStep j (fun p => Response.clock (slices P ρ r Y) p*(r p.1)^2*misses P ρ r Y p))
      (fluxLine (wall j (row R) (row r))) :=
  ((H.slow j).mul (H.misses_rise hj)).trans
    (edge_order H.coupled.first.zoom H.left.room.large hj)
end KineticCanards.Circuit
