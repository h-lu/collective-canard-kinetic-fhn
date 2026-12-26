module
public import Solution.RiseBarriers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A positive rising speed across the whole interval, including the terminal seam. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L R κ : ℝ}

namespace Rise
variable {Y Z : ℝ → ℝ} (P : Rise L R N κ)

def Trial (Y : ℝ → ℝ) := Start P.constPart P.linPart (1/(8*L)) Y

theorem first_bound (h : P.Trial Y) (ht : t ∈ Icc 0 (1/N)) : bottom L N t ≤ Y t := by
  have hn := P.scales.np
  have hl : 1/N ≤ 1 := (div_le_one hn).mpr (by linarith [P.scales.long])
  apply barrier (F := bottom L N) (by unfold bottom; fun_prop)
    (h.cont.mono (Icc_subset_Icc_right hl)) (by simp [bottom,h.zero]) _ ht
  intro z hz
  refine ⟨_,_,hasDerivAt_const_mul _,h.deriv z ⟨hz.1,hz.2.le.trans hl⟩,?_⟩
  intro he
  have hs : z*N ≤ 1 := (le_div_iff₀ hn).mp hz.2.le
  have hd : margin L*z ≤ Y z := by
    rw [← he,bottom]
    linarith [mul_le_mul_of_nonneg_right P.scales.long
      (mul_nonneg P.scales.mg.le hz.1),mul_nonneg P.scales.mg.le hz.1]
  have hu : Y z ∈ Icc 0 (4*margin L) := by
    refine ⟨(mul_nonneg P.scales.mg.le hz.1).trans hd,?_⟩
    rw [← he,bottom]
    linarith [mul_le_mul_of_nonneg_left hs P.scales.mg.le]
  rw [root_exact (show (1/(8*L))^2*z ≤ Y z from hd),P.lin]
  exact P.first_force (Ico_subset_Icc_self hz) hu

theorem later_bound (h : P.Trial Y) (ht : t ∈ Icc (1/N) 1) : lower L R N t ≤ Y t := by
  have hn := P.scales.np
  have ha : 1/N ∈ seg := ⟨by positivity,ht.1.trans ht.2⟩
  have hl : Icc (1/N) 1 ⊆ seg := Icc_subset_Icc_left ha.1
  have hc : ContinuousOn (lower L R N) seg := continuousOn_const.sub P.scales.allow_cont
  apply barrier (hc.mono hl) (h.cont.mono hl) _ _ ht
  · refine le_trans ?_ (P.first_bound h (right_mem_Icc.mpr ha.1))
    have he : bottom L N (1/N) = 4*margin L := by unfold bottom; field_simp
    rw [he]
    exact sub_le_self _ (P.scales.kernel_range ha).1.le
  intro z hz
  have hs := hl (Ico_subset_Icc_self hz)
  refine ⟨_,_,(P.scales.allow_deriv hs).const_sub (4*margin L),h.deriv z hs,?_⟩
  intro he
  rw [← he,root_exact (show (1/(8*L))^2*z ≤ lower L R N z from P.floor_bound hs),P.lin]
  exact P.lower_force hs

theorem global_lower (h : P.Trial Y) (ht : t ∈ seg) : margin L*t ≤ Y t := by
  rcases le_total t (1/N) with he|he
  · refine le_trans ?_ (P.first_bound h ⟨ht.1,he⟩)
    unfold bottom
    linarith [mul_le_mul_of_nonneg_right P.scales.long
      (mul_nonneg P.scales.mg.le ht.1),mul_nonneg P.scales.mg.le ht.1]
  exact (P.floor_bound ht).trans (P.later_bound h ⟨he,ht.2⟩)

theorem full (h : P.Trial Y) : P.Solution Y :=
  h.turn (by have := P.scales.lp; positivity) P.first_positive (fun _ ht => P.global_lower h ht)

theorem exists_trial : ∃ Y, P.Trial Y :=
  start ((P.cx.mul P.cb).add P.cf) (P.cg.sub P.cx) (by have := P.scales.lp; positivity)

theorem exists_solution : ∃ Y, P.Solution Y := P.exists_trial.imp fun _ h => P.full h

theorem solution_unique (h : P.Solution Y) (g : P.Solution Z) : EqOn Y Z seg :=
  Turn.unique h g (P.cg.sub P.cx)

theorem trial_of_solution (h : P.Solution Y) : P.Trial Y := by
  obtain ⟨X,hx⟩ := P.exists_trial
  have he := P.solution_unique h (P.full hx)
  have hi (t : ℝ) (ht : t ∈ seg) : (1/(8*L))^2*t ≤ Y t := by
    rw [he ht]
    exact P.global_lower hx ht
  exact ⟨h.zero,fun t ht => by rw [root_exact (hi t ht)]; exact h.deriv t ht⟩

theorem upper (h : P.Solution Y) (ht : t ∈ seg) : Y t ≤ upperWall L R N t := by
  have hc : ContinuousOn (upperWall L R N) seg := continuousOn_const.add P.scales.allow_cont
  apply barrier h.cont hc (h.zero.trans_le ((sq_nonneg _).trans (P.wall_size
    (left_mem_Icc.mpr zero_le_one)).1)) _ ht
  intro z hz
  have hz' := Ico_subset_Icc_self hz
  refine ⟨_,_,h.deriv z hz',(P.scales.allow_deriv hz').const_add (4*L^2),?_⟩
  intro he
  rw [he,P.lin]
  exact P.wall_force hz'

end Rise
end KineticCanards.Speed
