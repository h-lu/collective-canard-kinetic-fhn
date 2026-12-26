module
public import Solution.PassageRisePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Weighted estimates for the physical velocity on an ascending piece. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)

variable {K b Rm L A s a : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {X Y : ι → Leg}

def up (P : Physical K b Rm) (r : ι → ℝ) (X : ι → Leg) (p : ι × ℝ) :=
  (X p.1).up P (r p.1) p.2
def down (P : Physical K b Rm) (r : ι → ℝ) (X : ι → Leg) (p : ι × ℝ) :=
  (X p.1).down P (r p.1) p.2
def top (R r : ι → ℝ) (p : ι × ℝ) := Rise.size (count R r p.1) p.2
def edge (L : ℝ) (R r : ι → ℝ) (p : ι × ℝ) :=
  Speed.error (relax L) (count R r p.1) (R p.1) p.2

def upAcc (P : Physical K b Rm) (r : ι → ℝ) (X : ι → Leg) (p : ι × ℝ) :=
  (X p.1).riseA P (r p.1) p.2+(X p.1).riseB P (r p.1) p.2*up P r X p

def downAcc (P : Physical K b Rm) (r : ι → ℝ) (X : ι → Leg) (p : ι × ℝ) :=
  (X p.1).riseA P (r p.1) p.2+(X p.1).fallB P (r p.1) p.2*down P r X p

namespace Rising
variable (H : Rising l P L R r h d q X Y)
include H

theorem compare (hq : q =O[l] d) :
    ∃ C > 0, ∀ᶠ i in l, ∃ (u : Leg.Up P L (R i) (r i) (h i) (X i))
      (v : Leg.Up P L (R i) (r i) (h i) (Y i)), u.equation.Nearby v.equation (C*d i) := by
  obtain ⟨C,hc,h₀⟩ := H.near hq
  exact ⟨C,hc,((H.up₁.and H.up₂).and h₀).mono fun _ hi =>
    ⟨hi.1.1,hi.1.2,hi.2 _ _⟩⟩

theorem speed (hq : q =O[l] d) :
    Twin (line l) (axes d) (up P r X) (up P r Y) (top R r) := by
  obtain ⟨C,hc,hm⟩ := H.compare hq
  have hl := H.lp
  refine ⟨IsBigO.by_le (C := 3*L) (by positivity) (across_iff.mpr ?_),
    IsBigO.by_le (C := 3*L) (by positivity) (across_iff.mpr ?_),
    isBigO_iff.mpr ⟨Rise.lip L*C,across_iff.mpr ?_⟩⟩
  · filter_upwards [H.up₁] with i hi
    intro t ht
    rw [abs_of_nonneg (show 0 ≤ up P r X (i,t) from sqrt_nonneg _)]
    exact (hi.equation.speed_bounds hi.solution ht).2
  · filter_upwards [H.up₂] with i hi
    intro t ht
    rw [abs_of_nonneg (show 0 ≤ up P r Y (i,t) from sqrt_nonneg _)]
    exact (hi.equation.speed_bounds hi.solution ht).2
  filter_upwards [hm,H.step] with i hi hn
  obtain ⟨u,v,hv⟩ := hi
  intro t ht
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (mul_nonneg
    (show 0 ≤ top R r (i,t) from sqrt_nonneg _) (show 0 ≤ axes d (i,t) from hn))]
  exact (u.equation.vary _ u.tame u.solution v.solution hv ht).trans_eq (by
    unfold axes top count; ring)

theorem away : top R r =O[line l] up P r X ∧ top R r =O[line l] up P r Y := by
  have hl := H.lp
  have aux {Z : ι → Leg} (hz : ∀ᶠ i in l, Leg.Up P L (R i) (r i) (h i) (Z i)) :
      top R r =O[line l] up P r Z := by
    refine IsBigO.by_le (C := 8*L) (by positivity) (across_iff.mpr ?_)
    filter_upwards [hz] with i hi
    intro t ht
    rw [abs_of_nonneg (show 0 ≤ top R r (i,t) from sqrt_nonneg _)]
    have hh := (hi.equation.speed_bounds hi.solution ht).1
    rw [one_div,inv_mul_le_iff₀ (by positivity)] at hh
    exact hh
  exact ⟨aux H.up₁,aux H.up₂⟩

theorem bdd (hq : q =O[l] d) :
    Twin (line l) (axes d) (up P r X) (up P r Y) (fun _ => 1) :=
  (H.speed hq).trans (IsBigO.by_pos (Eventually.of_forall fun _ =>
    ⟨sqrt_nonneg _,sqrt_le_one.mpr (min_le_left _ _)⟩))

theorem track (hq : q =O[l] d) : Twin (line l) (axes d)
    (fun p => up P r X p-atLine X (Leg.ref P) p)
    (fun p => up P r Y p-atLine Y (Leg.ref P) p) (edge L R r) := by
  obtain ⟨C,hc,hm⟩ := H.compare hq
  have aux {Z : ι → Leg} (hz : ∀ᶠ i in l, Leg.Up P L (R i) (r i) (h i) (Z i)) :
      (fun p => up P r Z p-atLine Z (Leg.ref P) p) =O[line l] edge L R r := by
    refine isBigO_iff.mpr ⟨L*Rise.cap L,across_iff.mpr ?_⟩
    filter_upwards [hz] with i hi
    intro t ht
    rw [Real.norm_of_nonneg (show 0 ≤ edge L R r (i,t) from (hi.tame.window.error_pos ht).le)]
    exact hi.equation.track hi.tame hi.solution ht
  refine ⟨aux H.up₁,aux H.up₂,isBigO_iff.mpr ⟨Rise.trackLip L*C,across_iff.mpr ?_⟩⟩
  filter_upwards [hm,H.step] with i hi hn
  obtain ⟨u,v,hv⟩ := hi
  intro t ht
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (mul_nonneg
    (show 0 ≤ edge L R r (i,t) from (u.tame.window.error_pos ht).le) (show 0 ≤ axes d (i,t) from hn))]
  exact (u.equation.track_vary _ u.tame v.tame u.solution v.solution hv ht).trans_eq
    (by unfold axes edge count; ring)

end Rising
end KineticCanards.Passage
