module

public import Solution.Tilt
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Return from the signed centered coordinates to the exact weight and the
self-consistency equation of the statement. The Jacobian and constant
normalizing factor are kept until the last cancellation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards

theorem weight_pos (K D m w v : ℝ) : 0 < weight K D m w v := exp_pos _

theorem weight_cont (K D m w : ℝ) : Continuous (weight K D m w) := by
  unfold weight
  fun_prop

theorem weight_moment {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (m w : ℝ) (n : ℕ) :
    Integrable (fun v => v ^ n * weight K D m w v) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / D) (by positivity)
    (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simp only [Real.rpow_natCast] at hi
  refine (hi.norm.mul_const (exp ((K*m-w)^2 / D))).mono'
    ((continuous_id.pow n).mul (weight_cont K D m w)).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  unfold weight
  rw [norm_mul, norm_mul, mul_assoc, Real.norm_eq_abs (exp _), Real.norm_eq_abs (exp _),
    abs_of_pos (exp_pos _), abs_of_pos (exp_pos _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (norm_nonneg _)
  field_simp
  have hku := mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg v)
  linarith [sq_nonneg (K * m - w - v), sq_nonneg (K * m - w), sq_nonneg v, sq_nonneg (v^2)]

theorem weight_integrable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (m w : ℝ) :
    Integrable (weight K D m w) := by
  simpa using weight_moment hK hd m w 0

theorem weight_integral_pos {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (m w : ℝ) :
    0 < ∫ v, weight K D m w v :=
  integral_pos_of_integrable_nonneg_ne_zero (weight_cont _ _ _ _) (weight_integrable hK hd m w)
    (fun v => (weight_pos _ _ _ _ v).le) (weight_pos _ _ _ _ 0).ne'

theorem weight_centered {σ : ℝ} (hσ : 0 < σ) (K m w u : ℝ) :
    weight K (σ ^ 2) m w (m + σ * u) =
      weight K (σ ^ 2) m w m * Tilt.density K ((σ,m),(f m - w) / σ) u := by
  unfold weight Tilt.density
  rw [← exp_add, Tilt.logDensity_eq]
  unfold f
  congr 1
  field_simp
  ring

theorem integral_centered {σ : ℝ} (hσ : 0 < σ) (K m w : ℝ) :
    (∫ v, (v - m) * weight K (σ ^ 2) m w v) =
      σ ^ 2 * weight K (σ ^ 2) m w m * Tilt.moment K 1 ((σ,m),(f m - w) / σ) := by
  let F := fun v => (v - m) * weight K (σ ^ 2) m w v
  have h := Measure.integral_comp_mul_left (fun v => F (m + v)) σ
  rw [integral_add_left_eq_self, smul_eq_mul, abs_of_pos (inv_pos.mpr hσ)] at h
  have hr : (∫ u, F (m + σ * u)) =
      σ * weight K (σ ^ 2) m w m * Tilt.moment K 1 ((σ,m),(f m - w) / σ) := by
    unfold Tilt.moment
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    dsimp only [F, Tilt.term]
    rw [weight_centered hσ]
    ring
  rw [hr] at h
  have h2 := congrArg (fun t => σ * t) h
  rw [mul_inv_cancel_left₀ hσ.ne'] at h2
  change (∫ v, F v) = _
  rw [← h2]
  ring

namespace Tilt

/-- The curve in voltage coordinates, parametrized by signed noise. -/
def signedGraph (K : ℝ) (p : ℝ × ℝ) := f p.2 - p.1 * center K p

/-- The physical curve, parametrized by diffusivity. -/
def graph (K D m : ℝ) := signedGraph K (Real.sqrt D, m)

theorem signedGraph_smooth {K : ℝ} (hK : 128 ≤ K) :
    ContDiff ℝ ∞ (signedGraph K) := by
  have h := center_smooth hK
  unfold signedGraph f
  fun_prop

theorem signedGraph_even {K : ℝ} (hK : 128 ≤ K) (σ x : ℝ) :
    signedGraph K (-σ,x) = signedGraph K (σ,x) := by
  simp [signedGraph, center_neg hK]

@[simp] theorem graph_zero (K m : ℝ) : graph K 0 m = f m := by
  simp [graph, signedGraph]

theorem consistency_sq {K σ : ℝ} (hK : 128 ≤ K) (hσ : 0 < σ) (m w : ℝ) :
    w = signedGraph K (σ,m) ↔ meanConsistent K (σ ^ 2) m w := by
  have hd := sq_pos_of_pos hσ
  have h₁ : Integrable (fun v => v * weight K (σ ^ 2) m w v) := by
    simpa using weight_moment hK hd m w 1
  have h₀ := weight_integrable hK hd m w
  have h₂ := weight_integral_pos hK hd m w
  have hh := integral_centered hσ K m w
  simp_rw [sub_mul] at hh
  rw [integral_sub h₁ (h₀.const_mul m), integral_const_mul] at hh
  have hp := mul_pos hd (weight_pos K (σ ^ 2) m w m)
  unfold meanConsistent
  dsimp only
  rw [and_iff_right h₀, and_iff_right h₁, and_iff_right h₂, ← sub_eq_zero (a := ∫ v, v * weight K (σ ^ 2) m w v), hh,
    mul_eq_zero, or_iff_right hp.ne', center_iff hK, div_eq_iff hσ.ne']
  unfold signedGraph
  dsimp
  constructor <;> intro he <;> linarith

theorem consistency {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (m w : ℝ) :
    w = graph K D m ↔ meanConsistent K D m w := by
  simpa only [graph, Real.sq_sqrt hd.le] using consistency_sq hK (Real.sqrt_pos.mpr hd) m w

end Tilt
end KineticCanards
