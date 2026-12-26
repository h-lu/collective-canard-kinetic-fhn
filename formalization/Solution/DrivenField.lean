module
public import Solution.MovingGlobal
public import Solution.Damping
public import Solution.Dissipation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The random ODE after subtracting the additive voltage input. -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology NNReal ContDiff InnerProductSpace
namespace KineticCanards

theorem Moving.local_parametric {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace E] [ProperSpace F]
    {f : F × E → E} (hf : ContDiff ℝ 1 f) {g : ℝ → F} (hg : Continuous g) :
    Moving.Local (fun t x => f (g t,x)) := by
  intro T R
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := T+1)).exists_bound_of_continuousOn
    hg.continuousOn
  let C := closedBall (0:F × E) (max B R)
  have hk : IsCompact C := isCompact_closedBall _ _
  obtain ⟨K,hK⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hk
  obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨Real.toNNReal L,K,?_,fun x => hf.continuous.comp (hg.prodMk continuous_const)⟩
  intro t ht
  have he (x : E) (hx : x ∈ closedBall 0 R) : (g t,x) ∈ C := by
    rw [mem_closedBall,dist_zero_right] at hx
    rw [show C = closedBall (0:F × E) (max B R) from rfl,mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le_max (hB t ht) hx
  refine ⟨LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_),
    fun x hx => (hL _ (he x hx)).trans (Real.le_coe_toNNReal _)⟩
  simpa [Prod.dist_eq] using hK.dist_le_mul _ (he x hx) _ (he y hy)

theorem inner_plane (p q : Plane) : ⟪p,q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

namespace Driven

structure Range (K b ε : ℝ) : Prop where
  large : 128 ≤ K
  positive : 0 ≤ b
  slow : ε ∈ Icc 0 1

def drift (K b a ε m g : ℝ) (p : Plane) : Plane :=
  point (Gibbs.force K m (p 1) (p 0 + g)) (ε * (p 0 + g + a - b * p 1))

@[simp] theorem drift_voltage (K b a ε m g : ℝ) (p : Plane) :
    drift K b a ε m g p 0 = Gibbs.force K m (p 1) (p 0+g) := rfl

@[simp] theorem drift_recovery (K b a ε m g : ℝ) (p : Plane) :
    drift K b a ε m g p 1 = ε * (p 0 + g + a - b * p 1) := rfl

def vector (K b a ε : ℝ) (m g : ℝ → ℝ) (t : ℝ) := drift K b a ε (m t) (g t)

theorem smooth (K b a ε : ℝ) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => drift K b a ε p.1.1 p.1.2 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp [Gibbs.force] <;> fun_prop

variable {K b a ε : ℝ} {m g : ℝ → ℝ}

theorem vector_of_smooth (f : ℝ → ℝ → Plane → Plane)
    (hf : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × Plane => f p.1.1 p.1.2 p.2))
    (hm : Continuous m) (hg : Continuous g) : Moving.Local (fun t => f (m t) (g t)) :=
  by
    have hh := Moving.local_parametric (E := Plane) (F := ℝ × ℝ) hf (hm.prodMk hg)
    exact hh

theorem local_vector (K b a ε : ℝ) (hm : Continuous m) (hg : Continuous g) :
    Moving.Local (vector K b a ε m g) :=
  vector_of_smooth (drift K b a ε) ((smooth K b a ε).of_le (by simp)) hm hg

theorem scalar_dissipative (h : Range K b ε) {L : ℝ} (hL : K-1 ≤ L) (v w : ℝ) :
    2 * (v * (-w-L*v) + w * (ε*(v-b*w))) ≤ v^2 + w^2 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr h.slow.2) (sq_nonneg (v+w))
  have h₂ := mul_nonneg h.slow.1 (add_nonneg (sq_nonneg v) (sq_nonneg w))
  have h₃ := mul_nonneg (show 0 ≤ L by linarith [h.large]) (sq_nonneg v)
  have h₄ := mul_nonneg (mul_nonneg h.slow.1 h.positive) (sq_nonneg w)
  linarith

theorem dissipative (h : Range K b ε) (a m g : ℝ) (p q : Plane) :
    2 * ⟪p-q,drift K b a ε m g p - drift K b a ε m g q⟫_ℝ ≤ ‖p-q‖^2 := by
  rw [inner_plane,plane_norm_sq]
  simp only [PiLp.sub_apply,drift_voltage,drift_recovery,force_difference,sub_self,mul_zero,
    zero_sub,add_sub_add_right_eq_sub]
  have he : ε * (p 0 + g + a - b * p 1) - ε * (q 0 + g + a - b * q 1) =
      ε * (p 0-q 0-b * (p 1-q 1)) := by ring
  rw [he]
  exact scalar_dissipative h (friction_lower _ _ _) _ _

theorem mean_dist (K b a ε m n g : ℝ) (p : Plane) :
    ‖drift K b a ε m g p - drift K b a ε n g p‖ = |K| * |m-n| := by
  rw [drift,drift,point_sub,sub_self,force_difference,sub_self,sub_self,mul_zero,
    sub_zero,sub_zero,← abs_mul]
  have he := point_norm_sq (K*(m-n)) 0
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs]
  simpa using he

end Driven
end KineticCanards
