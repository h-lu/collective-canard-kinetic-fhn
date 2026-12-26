module
public import Solution.StaticEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Tracking the calibrated fibre on each leg and the fold over the full excursion. -/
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

theorem triangle_order {F G H : ι → Law} (hf : (fun i => W₂ (F i) (G i)) =O[l] w)
    (hg : (fun i => W₂ (G i) (H i)) =O[l] w) :
    (fun i => W₂ (F i) (H i)) =O[l] w :=
  (IsBigO.by_pos (Eventually.of_forall fun _ => ⟨w₂_nonneg _ _,w₂_triangle _ _ _⟩)).trans
    (hf.add hg)

theorem fibre_dist (hK : 128 ≤ K) {σ : ℝ} (hd : 0 < σ^2) (m n : ℝ) :
    W₂ (referenceLaw hK σ m) (referenceLaw hK σ n) ≤
      2*|m-n| + 2*|Tilt.signedGraph K (σ,m)-Tilt.signedGraph K (σ,n)| := by
  rw [referenceLaw_eq _ hd,referenceLaw_eq _ hd,← signed_graph hK,← signed_graph hK,
    ← spread_dirac (Tilt.graph K (σ^2) m) (Tilt.graph K (σ^2) n)]
  exact Gibbs.joint_dirac_le hK hd (ζ := Measure.dirac (Tilt.graph K (σ^2) m))
    (memLp_dirac (by finiteness)) m n _

def deviation (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  W₂ (laws P ρ r X p) (localLaw P.strong (slices P ρ r X) p)
def nearFold (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  W₂ (laws P ρ r X p) (referenceLaw P.strong (X p.1).σ (P.xf (X p.1).σ))
def noiseSize (X : ι → Tape) (i : ι) := (X i).σ

namespace Admissible
variable (H : Admissible l P A L ρ R r h X)
include H

theorem misfit :
    (fun p => actualY P ρ r X p-Tilt.graph K ((X p.1).σ^2) (stateX (slices P ρ r X) p))
      =O[zone l] primary R r := by
  have hs := (H.self.noise.comp (initial l)).pow 2
  simp only [one_pow] at hs
  refine ((hs.times H.self.accelerating.lag_bounds.1).sub H.self.velocity).fst.congr' ?_ .rfl
  filter_upwards [H.graph] with p hp
  rw [hp]; ring

theorem translation :
    (fun p => W₂ (laws P ρ r X p) (calibratedLaw K b (slices P ρ r X) p))
      =O[zone l] primary R r := by
  refine IsBigO.trans (IsBigO.by_pos ?_) H.misfit.norm_left
  filter_upwards [H.good.cost] with p hp
  refine ⟨w₂_nonneg _ _,?_⟩
  simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,sqrt_sq_eq_abs,Real.norm_eq_abs]
    using! hp.full.translate (X p.1).σ (r p.1) (stateX (slices P ρ r X) p)
      (actualY P ρ r X p) (stateX (slices P ρ r X) p)
        (Tilt.graph K ((X p.1).σ^2) (stateX (slices P ρ r X) p))

variable (hs : ∀ᶠ i in l, 0 < (X i).σ)
include hs

theorem tracking :
    deviation P ρ r X =O[zone l] fun p => primary R r p+(X p.1).σ*r p.1 := by
  have hp : ∀ᶠ p in zone l, 0 ≤ primary R r p ∧ 0 ≤ (X p.1).σ*r p.1 :=
    H.heights.and ((initial l).eventually (hs.and H.zoom.rp)) |>.mono
      fun _ h => ⟨(sq_nonneg _).trans h.1.1,(mul_pos h.2.1 h.2.2).le⟩
  have hw : primary R r =O[zone l] (fun p => primary R r p+(X p.1).σ*r p.1) :=
    IsBigO.by_pos (hp.mono fun _ h => ⟨h.1,le_add_of_nonneg_right h.2⟩)
  have hr : (fun p : Zone ι => (X p.1).σ*r p.1) =O[zone l]
      (fun p => primary R r p+(X p.1).σ*r p.1) :=
    IsBigO.by_pos (hp.mono fun _ h => ⟨h.2,le_add_of_nonneg_left h.1⟩)
  refine triangle_order (H.translation.trans hw) ((H.strand.proximity hs).trans ?_)
  simp only [wide,mul_add]
  exact hr.add (H.good.size.mul_const_order hw)

theorem fold_distance :
    (fun p => W₂ (localLaw P.strong (slices P ρ r X) p)
      (referenceLaw P.strong (X p.1).σ (P.xf (X p.1).σ))) =O[zone l] lift R := by
  have hσ := H.self.noise.fst.comp_tendsto (initial l)
  have ht : Twin (zone l) (lift R) (stateX (slices P ρ r X))
      (fun p => P.xf (X p.1).σ) (fun _ => 1) := by
    refine Twin.one H.good.height ((H.self.noise.smooth P.smooth_xf).fst.comp_tendsto
      (initial l)) (H.self.pos.fst.congr' ?_ .rfl)
    exact Eventually.of_forall fun p => (add_sub_cancel_left _ _).symm
  have hg := ((Twin.same hσ).pair ht).smooth (Tilt.signedGraph_smooth P.strong)
  refine IsBigO.trans (IsBigO.by_pos ?_)
    ((ht.gap.norm_left.const_mul_left 2).add (hg.gap.norm_left.const_mul_left 2))
  filter_upwards [(initial l).eventually hs] with p hp
  simp only [Real.norm_eq_abs]
  exact ⟨w₂_nonneg _ _,fibre_dist P.strong (sq_pos_of_pos hp) _ _⟩

theorem near : nearFold P ρ r X =O[zone l] lift R := by
  have hw : primary R r =O[zone l] lift R := by
    refine H.weight_small.trans ?_
    simp only [sq]
    exact (isBigO_refl ..).right_order (H.zoom.bounded.comp_tendsto (initial l))
  have hf := H.good.size.mul_const_order ((root_radius H.zoom).comp_tendsto (initial l))
  exact triangle_order ((H.tracking hs).trans (hw.add hf)) (H.fold_distance hs)

theorem rising (hr : r =O[l] noiseSize X) (hj : j.rising = true) :
    (fun p => deviation P ρ r X (place j p)) =O[line (rows l)]
      (fun p => (X p.1.1).σ*r p.1.1) := by
  have hp := stage_map l j
  refine ((H.tracking hs).comp_tendsto hp).trans ?_
  simp only [Function.comp_def,primary,place,idx_side,weight₁,size₁,hj,ite_true,mul_one,sq]
  exact ((hr.mul (isBigO_refl r l)).comp_tendsto ((rows_fst l).comp (line_fst _))).add
    (isBigO_refl ..)

end Admissible
end KineticCanards.Circuit
