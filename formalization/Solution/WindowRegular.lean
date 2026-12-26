module
public import Solution.HistoryInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compact estimates on the equal-height geometry, including the
degenerating landing at radius zero. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Tilt
open EvenDescent
variable {K b Rm d D E R : ℝ}

namespace Window
variable (h : Window K b d Rm) (hK : 128 ≤ K)
include h hK

theorem tangent_smooth (S : Set ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => tangent K p.1 p.2) (Icc 0 d ×ˢ S) := by
  have hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fold K p.1) (Icc 0 d ×ˢ S) :=
    h.smooth.comp contDiffOn_fst (fun _ h => h.1)
  have hs := lift_smooth (slope_smooth hK)
    (right_even (signedGraph_smooth hK) (signedGraph_even hK))
  exact hs.comp (contDiffOn_fst.prodMk (hf.add contDiffOn_snd))
    (fun p hp => ⟨hp.1.1,mem_univ _⟩)

theorem bend_smooth (S : Set ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => bend K p.1 p.2) (Icc 0 d ×ˢ S) := by
  have hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fold K p.1) (Icc 0 d ×ˢ S) :=
    h.smooth.comp contDiffOn_fst (fun _ h => h.1)
  have hs := lift_smooth (curvature_smooth hK)
    (right_even (slope_smooth hK) (right_even (signedGraph_smooth hK) (signedGraph_even hK)))
  exact hs.comp (contDiffOn_fst.prodMk (hf.add contDiffOn_snd))
    (fun p hp => ⟨hp.1.1,mem_univ _⟩)

theorem rise_change :
    ∃ C > 0, ∀ D ∈ Icc 0 d, ∀ E ∈ Icc 0 d, ∀ z ∈ Icc (-2:ℝ) 2,
      |rise K D z - rise K E z| ≤ C * |D-E| * |z| := by
  obtain ⟨C,hc⟩ := (h.tangent_smooth hK (Icc (-2) 2)).exists_lipschitzOnWith (by simp)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨C+1,by positivity,fun D hD E hE z hz => ?_⟩
  obtain ⟨x,hx,he⟩ := Rise.between_slope (fun t => (rise_deriv hK D t).sub (rise_deriv hK E t)) z 0
  simp only [Pi.sub_apply,sub_zero,rise_at_zero,sub_self] at hx he
  have hx' := hx.trans (abs_le.mpr hz)
  have hv : x ∈ Icc (-2:ℝ) 2 := abs_le.mp hx'
  have he' := hc.dist_le_mul (x := (D,x)) ⟨hD,hv⟩ (y := (E,x)) ⟨hE,hv⟩
  simp only [Prod.dist_eq,dist_self,max_eq_left (abs_nonneg (D-E)),Real.dist_eq] at he'
  rw [he,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (he'.trans (by nlinarith [abs_nonneg (D-E)])) (abs_nonneg _)

theorem bend_limits :
    ∃ c > 0, ∃ C > 0, ∀ D ∈ Icc 0 d, ∀ z ∈ Icc (-1:ℝ) (1/2),
      bend K D z ∈ Icc c C := by
  have hh := (h.bend_smooth hK (Icc (-1) (1/2))).continuousOn
  obtain ⟨c,hc,hc'⟩ := (isCompact_Icc.prod isCompact_Icc).exists_forall_le' hh
    (a := 0) (fun p hp => (h.shape _ hp.1).convex _ hp.2)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hh
  refine ⟨c,hc,|C|+1,by positivity,fun D hD z hz => ⟨hc' (D,z) ⟨hD,hz⟩,?_⟩⟩
  exact (le_abs_self _).trans ((hC (D,z) ⟨hD,hz⟩).trans (by linarith [le_abs_self C]))

end Window
end KineticCanards.Tilt
