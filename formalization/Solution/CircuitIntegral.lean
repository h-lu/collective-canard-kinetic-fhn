module
public import Solution.MeanOrder
public import Solution.FallDuration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Displacement on one segment and the sum over the two descending segments. -/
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


def atStep (j : Stage) (F : Zone ι → ℝ) (i : ι × ℕ) (t : ℝ) := F (i.1,idx j i.2,t)
def delta (j : Stage) (F : Zone ι → ℝ) := displacement (atStep j F)
def descent (F : Zone ι → ℝ) (i : ι × ℕ) := atStep dL F i 1-atStep dR F i 0
def tick (X : ι → Slice) (F : Zone ι → ℝ) (p : Zone ι) := Response.clock X p*F p
def alongStep (j : Stage) (F : Zone ι → ℝ) := fluxLine (atStep j F)
def flat (j : Stage) (R r : ι → ℝ) := slow j (row R) (row r)

theorem past_gradient {X : ι → Slice} {F G : Zone ι → ℝ} (H : Moving l X F G) (j : Stage) :
    ∀ᶠ p in rows l, Gradient (atStep j F p) (atStep j (tick X G) p) :=
  ((rows_fst l).eventually H).mono fun _ hi => ⟨(hi.2 _).cont,(hi.2 _).deriv⟩

theorem past_sum {X : ι → Slice} {F G : Zone ι → ℝ} (H : Moving l X F G) :
    (fun p => delta dL F p+delta dR F p) =ᶠ[rows l] descent F := by
  filter_upwards [(rows_fst l).eventually H] with p hp
  have he : atStep dR F p 1 = atStep dL F p 0 := (glued_iff.mp hp.1 p.2).2.2.1
  simp only [descent,delta,displacement,he]
  ring

theorem Compared.step_nn (H : Compared l P A L ρ R r h d q X Y) :
    ∀ᶠ i in l, 0 ≤ d i := (rows_iff.mp H.change.nn).mono fun _ h => h 0

theorem Compared.slow (H : Compared l P A L ρ R r h d q X Y) (j : Stage) :
    Twin (line (rows l)) (axes (row d))
      (alongStep j (fun p => Response.clock (slices P ρ r X) p*(r p.1)^2))
      (alongStep j (fun p => Response.clock (slices P ρ r Y) p*(r p.1)^2))
      (fluxLine (flat j R r)) := by
  refine ((H.times.toTwin.mul (Twin.self (fun p : Zone ι => r p.1^2))).comp
    (stage_map l j)).rhs ?_
  filter_upwards [((rows_fst l).comp (line_fst _)).eventually H.left.zoom.rp] with p hp
  simp only [time_id,place,idx_side,fluxLine,flat,Circuit.slow,row,count]
  exact div_mul_cancel₀ _ (sq_pos_of_pos hp).ne'

theorem Compared.step (H : Compared l P A L ρ R r h d q X Y) {F G : Zone ι → ℝ} (j : Stage)
    (hf : Twin (zone l) (lift d) F G (fun p => (r p.1)^2*w p.1)) :
    Twin (line (rows l)) (axes (row d))
      (alongStep j (tick (slices P ρ r X) F)) (alongStep j (tick (slices P ρ r Y) G))
      (fluxLine (fun i s => flat j R r i s*row w i)) := by
  refine ((H.times.toTwin.mul hf).comp (stage_map l j)).rhs ?_
  filter_upwards [((rows_fst l).comp (line_fst _)).eventually H.left.zoom.rp] with p hp
  simp only [time_id,place,idx_side,fluxLine,flat,Circuit.slow,row,count]
  simp only [Function.comp_apply] at hp
  field_simp

theorem past_down {w' : ι × ℕ → ℝ} {F G E D : Zone ι → ℝ}
    (he : Moving l (slices P ρ r X) E F) (hh : Moving l (slices P ρ r Y) D G)
    (hb : ∀ j : Stage, j.rising = false → Twin (rows l) (row d) (delta j E) (delta j D) w') :
    Twin (rows l) (row d) (descent E) (descent D) w' :=
  ((hb dL rfl).add (hb dR rfl)).congr (past_sum he) (past_sum hh)

theorem Aligned.drop_y (H : Aligned l P A L ρ R r h d X Y) :
    Twin (rows l) (row d) (descent (relativeY P ρ r X)) (descent (relativeY P ρ r Y))
      (fun i => row R i^2*row (loss R r) i) := by
  apply past_down H.fst.field H.snd.field
  intro j hj
  have hu := (fall_envelope (H.left.zoom.comp (rows_fst l)) hj).mul
    ((rows_fst l).eventually H.left.zoom.nonneg)
  refine (hu.twin H.change.nn (past_gradient H.fst.field j) (past_gradient H.snd.field j)
    (H.step j H.dotY)).rhs (Eventually.of_forall fun i => ?_)
  change R i.1*loss R r i.1*R i.1 = R i.1^2*loss R r i.1
  ring
end KineticCanards.Circuit
