module
public import Solution.QuantileBound
public import Solution.Shift
public import Solution.Spatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Square-integrability of the conditionally sampled joint law for every P₂ marginal. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace KineticCanards

theorem point_norm_sq (v w : ℝ) : ‖point v w‖^2 = v^2 + w^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]

theorem point_sub (v w x y : ℝ) : point v w - point x y = point (v-x) (w-y) := by
  rw [← point_eta (point v w - point x y)]
  simp

theorem point_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    MemLp (fun x => point (f x) (g x)) 2 P := by
  have hm := hf.aestronglyMeasurable.aemeasurable.prodMk hg.aestronglyMeasurable.aemeasurable
  have hp : AEMeasurable (fun x => point (f x) (g x)) P :=
    point_continuous.measurable.comp_aemeasurable hm
  apply (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mpr
  simp only [point_norm_sq]
  exact hf.integrable_sq.add hg.integrable_sq

namespace Gibbs

def sample (K D m : ℝ) (p : ℝ × ℝ) := point (quantile K D m p.1 p.2) p.1

@[simp] theorem sample_voltage (K D m : ℝ) (p : ℝ × ℝ) :
    sample K D m p 0 = quantile K D m p.1 p.2 := rfl

@[simp] theorem sample_recovery (K D m : ℝ) (p : ℝ × ℝ) :
    sample K D m p 1 = p.1 := rfl

variable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (m w : ℝ)
include hK hd

theorem moment_finite (n : ℕ) : Integrable (fun v => v^n) (voltage K D m w) := by
  apply (integrable_withDensity_iff_integrable_smul'
    (ρ_continuous K D m w).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  apply ((weight_moment hK hd m w n).div_const (Z K D m w)).congr
  refine ae_of_all _ fun v => ?_
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (ρ_pos hK hd m w v).le]
  unfold ρ
  ring

theorem voltage_memLp : MemLp id 2 (voltage K D m w) := by
  apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr
  simpa using moment_finite hK hd m w 2

theorem quantile_memLp : MemLp (quantile K D m w) 2 unit := by
  have hm := voltage_memLp hK hd m w
  rw [← quantile_law hK hd] at hm
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (quantile_measurable_right hK hd _ _).aemeasurable).mp hm

theorem quantile_integral (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ u, f (quantile K D m w u) ∂unit) = ∫ v, f v ∂(voltage K D m w) := by
  rw [← quantile_law hK hd]
  exact (integral_map (quantile_measurable_right hK hd _ _).aemeasurable
    hf.aestronglyMeasurable).symm

theorem sample_measurable : Measurable (sample K D m) :=
  point_continuous.measurable.comp ((quantile_measurable hK hd m).prodMk measurable_fst)

theorem quantile_memLp_prod {ζ : Measure ℝ} [IsFiniteMeasure ζ] (hζ : MemLp id 2 ζ) :
    MemLp (fun p : ℝ × ℝ => quantile K D m p.1 p.2) 2 (ζ.prod unit) := by
  have hk : 0 < K-1 := by linarith
  have h₀ := ((quantile_memLp hK hd m 0).comp_snd ζ).norm
  have h₁ := (hζ.comp_fst unit).norm.const_mul (K-1)⁻¹
  apply (h₀.add h₁).of_le (quantile_measurable hK hd m).aestronglyMeasurable
  apply ae_of_all
  intro p
  simp only [Real.norm_eq_abs,Pi.add_apply,id_eq]
  apply le_trans _ (le_abs_self _)
  have h := quantile_displacement hK hd m p.1 m 0 p.2
  rw [sub_zero, sub_right_comm,sub_self,zero_sub,abs_neg,div_eq_inv_mul] at h
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans h)

theorem sample_memLp {ζ : Measure ℝ} [IsFiniteMeasure ζ] (hζ : MemLp id 2 ζ) :
    MemLp (sample K D m) 2 (ζ.prod unit) :=
  point_memLp (quantile_memLp_prod hK hd m hζ) (hζ.comp_fst unit)

variable {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ)

def joint (hK : 128 ≤ K) (hd : 0 < D) (m : ℝ) {ζ : Measure ℝ} [IsProbabilityMeasure ζ]
    (hζ : MemLp id 2 ζ) : Law := lawOf (sample_memLp hK hd m hζ)

@[simp] theorem joint_val : (joint hK hd m hζ).val = (ζ.prod unit).map (sample K D m) := rfl

@[simp] theorem joint_recovery : recovery (joint hK hd m hζ) = ζ := by
  rw [recovery, joint_val,Measure.map_map (coordinate_lipschitz 1).continuous.measurable
    (sample_measurable hK hd _)]
  exact Measure.fst_prod

end Gibbs
end KineticCanards
