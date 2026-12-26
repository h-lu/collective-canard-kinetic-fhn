module
public import Solution.FallBarriers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Construction and two-sided estimates through the descending crossing. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L n m η δ ι : ℝ}

namespace Fall
variable (P : Fall L n η) {Y Z : ℝ → ℝ}

theorem first_bound (h : P.Trial Y) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    first L n t ≤ Y t := by
  have hs : Icc (0:ℝ) (1/2) ⊆ seg := Icc_subset_Icc_right (by norm_num)
  apply barrier (F := first L n) (by unfold first square mass; fun_prop)
    (h.cont.mono hs) (by simp [first,square,h.zero]) _ ht
  intro z hz
  have hz' := Ico_subset_Icc_self hz
  have hu := hs hz'
  refine ⟨_,_,(square_deriv n z).const_mul ((1/L)^2),h.deriv z hu,?_⟩
  intro he
  have hv : (1/(8*L))^2*z ≤ first L n z := by
    refine (P.reg_floor hu).trans ?_
    unfold first
    linarith only [mul_nonneg (sq_nonneg (1/L))
      ((mul_nonneg P.np.le hu.1).trans (P.square_bounds hu).1)]
  rw [← he,root_exact hv]
  exact P.first_force hz'

theorem later_bound (h : P.Trial Y) (ht : t ∈ Icc (1/2:ℝ) 1) :
    later L n t ≤ Y t := by
  have hs : Icc (1/2:ℝ) 1 ⊆ seg := Icc_subset_Icc_left (by norm_num)
  apply barrier (F := later L n) (by unfold later; fun_prop)
    (h.cont.mono hs) _ _ ht
  · refine le_trans ?_ (P.first_bound h (right_mem_Icc.mpr (by norm_num)))
    unfold later first square mass
    linarith only [mul_nonneg (sq_nonneg (1/L)) P.np.le]
  intro z hz
  have hz' := Ico_subset_Icc_self hz
  have hu := hs hz'
  refine ⟨_,_,((hasDerivAt_id' z).const_sub (3/2)).const_mul _,h.deriv z hu,?_⟩
  intro he
  rw [← he,root_exact ((P.reg_floor hu).trans (P.later_size hz').1)]
  exact P.later_force hz'

theorem lower_bound (h : P.Trial Y) (ht : t ∈ seg) : (1/L)^2/8*square n t ≤ Y t := by
  rcases le_total t (1/2) with he|he
  · refine le_trans ?_ (P.first_bound h ⟨ht.1,he⟩)
    unfold first
    linarith only [mul_nonneg (sq_nonneg (1/L))
      ((mul_nonneg P.np.le ht.1).trans (P.square_bounds ht).1)]
  exact (P.later_size ⟨he,ht.2⟩).1.trans (P.later_bound h ⟨he,ht.2⟩)

theorem full (h : P.Trial Y) : P.Solution Y :=
  h.turn (by have := P.lp; positivity) P.fast_start
    (fun _ ht => (P.reg_floor ht).trans (P.lower_bound h ht))

theorem exists_trial : ∃ Y, P.Trial Y :=
  start (P.ca.add P.cf) (P.cb.add P.cg) (by have := P.lp; positivity)

theorem exists_solution : ∃ Y, P.Solution Y := P.exists_trial.imp fun _ h => P.full h

theorem solution_unique (h : P.Solution Y) (g : P.Solution Z) : EqOn Y Z seg :=
  Turn.unique h g (P.cb.add P.cg)

theorem upper_bound (h : P.Solution Y) (ht : t ∈ seg) : Y t ≤ wall n t := by
  apply barrier h.cont (G := wall n) (by unfold wall square mass; fun_prop)
    (by simp [wall,square,h.zero]) _ ht
  intro z hz
  have hu := Ico_subset_Icc_self hz
  refine ⟨_,_,h.deriv z hu,(square_deriv n z).const_mul 100,?_⟩
  intro he
  rw [he]
  exact P.wall_force hu

theorem speed_bounds (h : P.Solution Y) (ht : t ∈ seg) :
    speed Y t ∈ Icc (weight n t/(8*L)) (10*weight n t) := by
  have hl := P.lp
  have hp := P.np
  have hw : 0 ≤ weight n t := add_nonneg (mul_nonneg hp.le ht.1) (sqrt_nonneg _)
  obtain ⟨ha,hb⟩ := weight_bounds hp ht.1
  constructor
  · obtain ⟨X,hx⟩ := P.exists_trial
    apply le_sqrt_of_sq_le
    rw [P.solution_unique h (P.full hx) ht]
    refine le_trans ?_ (P.lower_bound hx ht)
    field_simp
    linarith only [hb,sq_nonneg (weight n t)]
  · refine sqrt_le_iff.mpr ⟨by positivity,(P.upper_bound h ht).trans ?_⟩
    unfold wall
    linarith only [ha]

theorem speed_mass (h : P.Solution Y) (ht : t ∈ seg) : speed Y t ≤ 10*mass n t :=
  (sqrt_le_sqrt (P.upper_bound h ht)).trans (P.wall_bound ht)

theorem acc_bound (h : P.Solution Y) (ht : t ∈ seg) :
    |P.rhs t (speed Y t)| ≤ 100*n*mass n t := by
  have hm := mass_ge P.np ht.1
  have hn := P.np
  have hd := mul_le_mul_of_nonneg_right P.hu hn.le
  have hf : |P.F t| ≤ n*mass n t :=
    (P.force t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have ha : |P.A t| ≤ 8*n := by rw [abs_of_nonneg (P.a t ht).1]; exact (P.a t ht).2
  have hb : |P.linPart t| ≤ 9*n := by
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (P.b t ht).1]
    linarith only [(P.b t ht).2,P.slow t ht,hd,hn]
  unfold rhs constPart
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (show 0 ≤ speed Y t from sqrt_nonneg _)]
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add ha hf))
    (mul_le_mul hb (P.speed_mass h ht) (sqrt_nonneg _) (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hm hn.le,hn]

end Fall
end KineticCanards.Speed
