module
public import Solution.GibbsStationary
public import Solution.MeanSquare
import Mathlib.Tactic.Linarith

/-! Uniform transport control as both the mean input and the recovery law vary. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace KineticCanards

theorem point_norm_le (v w : ℝ) : ‖point v w‖ ≤ |v| + |w| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [point_norm_sq,add_sq,sq_abs,sq_abs]
  linarith [mul_nonneg (abs_nonneg v) (abs_nonneg w)]

def spread (ζ : Measure ℝ) (r : ℝ) : ℝ := rms ζ (fun w => w-r)

theorem spread_nonneg (ζ : Measure ℝ) (r : ℝ) : 0 ≤ spread ζ r := rms_nonneg _ _

namespace Gibbs
variable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D)
include hK hd

theorem displacement (m w n r u : ℝ) :
    |quantile K D m w u - quantile K D n r u| ≤ 2 * |m - n| + |w - r| := by
  have hK₀ : 0 < K := by linarith
  apply (quantile_displacement hK hd m w n r u).trans
  apply (div_le_iff₀ (by linarith : 0 < K-1)).mpr
  rw [show K*m-w-(K*n-r) = K*(m-n)-(w-r) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hK₀]
  nlinarith [abs_nonneg (m-n),abs_nonneg (w-r)]

theorem sample_displacement (m w n r u : ℝ) :
    ‖sample K D m (w,u) - sample K D n (r,u)‖ ≤ 2 * |m-n| + 2 * |w-r| := by
  simp only [sample,point_sub]
  apply (point_norm_le _ _).trans
  linarith [displacement hK hd m w n r u]

variable {ζ ξ : Measure ℝ} [IsProbabilityMeasure ζ] [IsProbabilityMeasure ξ]
    (hζ : MemLp id 2 ζ) (hξ : MemLp id 2 ξ)

theorem joint_transport (m n : ℝ) {g : ℝ → ℝ} (hg : MeasurePreserving g ζ ξ) :
    W₂ (joint hK hd m hζ) (joint hK hd n hξ) ≤ 2 * |m - n| + 2 * rms ζ (id - g) := by
  have h := hg.prod (MeasurePreserving.id unit)
  have h₁ := sample_memLp hK hd m hζ
  have h₂ := (sample_memLp hK hd n hξ).comp_measurePreserving h
  have he : (joint hK hd n hξ).val = (ζ.prod unit).map (sample K D n ∘ Prod.map g id) := by
    rw [joint_val,← Measure.map_map (sample_measurable hK hd _) h.measurable,h.map_eq]
  have hm : MemLp (id - g) 2 ζ := hζ.sub (hξ.comp_measurePreserving hg)
  apply (w₂_map_rms_le h₁ h₂ (joint_val hK hd m hζ) he).trans
  rw [← rms_comp hm (measurePreserving_fst (ν := unit))]
  apply rms_affine (h₁.sub h₂) (hm.comp_measurePreserving measurePreserving_fst)
    (by positivity) (by norm_num)
  exact fun p => sample_displacement hK hd _ _ _ _ _

theorem joint_le (m n : ℝ) :
    W₂ (joint hK hd m hζ) (joint hK hd n hζ) ≤ 2 * |m-n| := by
  simpa [rms] using joint_transport hK hd hζ hζ m n (MeasurePreserving.id ζ)

theorem joint_dirac_le (m n r : ℝ) :
    W₂ (joint hK hd m hζ) (joint hK hd n (ζ := Measure.dirac r) (memLp_dirac (by finiteness))) ≤
      2 * |m - n| + 2 * spread ζ r := by
  have hg : MeasurePreserving (fun _ => r) ζ (Measure.dirac r) :=
    ⟨measurable_const, by simp [Measure.map_const]⟩
  exact joint_transport hK hd hζ _ m n hg

end Gibbs
end KineticCanards
