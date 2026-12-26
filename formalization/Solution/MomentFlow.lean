module
public import Solution.ModeLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The moment hierarchy on the entire time axis. No regularity of
the density has been assumed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff NNReal
namespace KineticCanards
open KineticCanards.Dual Moments

variable {μ : ℝ → Law} {V : Plane → ℝ} {K b a ε D L : ℝ}

theorem FP.periodic_flow (hf : FP K b a ε D univ μ) (hP : Function.Periodic μ L)
    (hL : 0 < L) (hK : 128 ≤ K) (hb : b ∈ Ioc (0:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) 1) (hD : 0 ≤ D) :
    MomentFlow K b a ε D μ := by
  refine ⟨hf,hf.periodic_moments hP hL hK hb he hD,?_⟩
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le)
    (continuousOn_univ.mp hf.1.meanX).abs.continuousOn
  refine ⟨|x (μ r)|,fun t => ?_⟩
  obtain ⟨u,hu,he'⟩ := hP.exists_mem_Ico₀ hL t
  rw [he']
  exact hr (Ico_subset_Icc_self hu)

namespace MomentFlow
variable (H : MomentFlow K b a ε D μ) (h : Mode V)
include H h

theorem evolves :
    EvolvesOn univ (observable μ V) (applied K b a ε D (fun t => x (μ t)) μ V) ∧
    ∃ C ≥ 0, ∀ t, ‖applied K b a ε D (fun t => x (μ t)) μ V t‖ ≤ C := by
  obtain ⟨M,hM⟩ := H.bound
  have hv := fun n => mask_test n h.smooth
  let A := fun n => observable μ (mask n V)
  let B := fun n => applied K b a ε D (fun t => x (μ t)) μ (mask n V)
  have ha (t : ℝ) (_ : t ∈ univ) :
      Tendsto (fun n => A n t) atTop (𝓝 (observable μ V t)) := by
    apply growth_limit H.all t (F := fun n => mask n V) (V := V) (fun n => (hv n).cont)
      (h.growth.mul (Growth.bounded (fun n p => window_le n p)))
    intro p
    filter_upwards [window_eventually p] with n hn
    rw [mask,hn,mul_one]
  obtain ⟨k,C,hC,hg⟩ := mask_growth (K := K) (b := b) (a := a) (ε := ε) (D := D) h hM
  have hb (t : ℝ) (_ : t ∈ univ) : Tendsto (fun n => B n t) atTop
      (𝓝 (applied K b a ε D (fun t => x (μ t)) μ V t)) := by
    exact growth_limit H.all t (F := fun n => spatial K b a ε D (x (μ t)) (mask n V))
      (fun n => ((hv n).spatial_test _ _ _ _ _ _).cont)
      ⟨k,C,hC,fun n => hg (n,t)⟩ (masked_eventually h _ _ _ _ _ _)
  obtain ⟨R,hR,hr⟩ := H.all k
  have hi (n : ℕ) (t : ℝ) (_ : t ∈ univ) : ‖B n t‖ ≤ C*R := by
    have hi := norm_integral_le_of_norm_le (f := spatial K b a ε D (x (μ t)) (mask n V)) ((hr t).1.const_mul C) (ae_of_all _ (hg (n,t)))
    rw [integral_const_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (hr t).2 hC)
  refine ⟨(EvolvesOn.limit .entire (A := A) (B := B) (fun n =>
    H.equation.evolves .entire (hv n)) ha hb (fun n =>
      ((hv n).spatial_continuous H.equation.1 _ _ _ _ _).aestronglyMeasurable MeasurableSet.univ)
        continuousOn_const hi).1,C*R,by positivity,?_⟩
  intro t
  exact le_of_tendsto (hb t (mem_univ _)).norm (Eventually.of_forall fun n => hi n t (mem_univ _))

theorem continuous : Continuous (observable μ V) := by
  obtain ⟨he,C,hC,hb⟩ := H.evolves h
  apply LipschitzWith.continuous (K := (⟨C,hC⟩ : ℝ≥0))
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [dist_eq_norm_sub,he s (mem_univ _) t (mem_univ _),Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hb r)

theorem split : applied K b a ε D (fun t => x (μ t)) μ V =
    fun t => observable μ (spatial K b a ε D 0 V) t + K*observable μ (fun p => p 0) t *
      observable μ (dV V) t := by
  ext t
  unfold applied observable
  conv_lhs => enter [2,p]; rw [spatial_split]
  rw [integral_add ((h.op _ _ _ _ _ _).integrable H.all _)
    ((h.dv.integrable H.all _).const_mul _),integral_const_mul]
  rfl

theorem derivative (t : ℝ) :
    HasDerivAt (observable μ V) (applied K b a ε D (fun s => x (μ s)) μ V t) t := by
  apply (H.evolves h).1.deriv _ (by simp)
  rw [H.split h]
  exact ((H.continuous (h.op _ _ _ _ _ _)).add
    ((continuous_const.mul (H.continuous (Mode.coord 0))).mul (H.continuous h.dv))).continuousOn

theorem smooth : ContDiff ℝ ∞ (observable μ V) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing V with
  | zero => simpa using H.continuous h
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (H.derivative h t).differentiableAt,by simp,?_⟩
    rw [show deriv (observable μ V) = _ from funext fun t => (H.derivative h t).deriv,H.split h]
    exact (ih (h.op _ _ _ _ _ _)).add
      ((contDiff_const.mul (ih (Mode.coord 0))).mul (ih h.dv))

end MomentFlow
end KineticCanards
