module
public import Solution.FibreRoot
public import Solution.Spread
import Mathlib.Tactic.Linarith

/-!
Change the voltage input while preserving the recovery coordinate and the
conditional quantile. This lets one compare an arbitrary initial coupling
with stationary solutions at nearby fixed inputs.
-/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace KineticCanards.Gibbs

def recalibrate (K D m n : ℝ) (p : Plane) : Plane :=
  sample K D n (p 1, cdf (voltage K D m (p 1)) (p 0))

@[simp] theorem recalibrate_recovery (K D m n : ℝ) (p : Plane) :
    recalibrate K D m n p 1 = p 1 := rfl

variable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D)
include hK hd

theorem cdf_prod (m : ℝ) :
    Measurable (fun p : ℝ × ℝ => cdf (voltage K D m p.2) p.1) := by
  exact measurable_uncurry_of_continuous_of_measurable
    (u := fun x w => cdf (voltage K D m w) x)
    (fun w => continuous_iff_continuousAt.mpr fun x => (cdf_deriv hK hd m w x).continuousAt)
    (cdf_measurable hK hd m)

omit hK hd in
theorem joint_measurable {g : ℝ × ℝ → ℝ} (h : Measurable g) :
    Measurable (fun p : Plane => g (p 0,p 1)) :=
  h.comp ((coordinate_lipschitz 0).continuous.measurable.prodMk
    (coordinate_lipschitz 1).continuous.measurable)

theorem cdf_joint (m : ℝ) :
    Measurable (fun p : Plane => cdf (voltage K D m (p 1)) (p 0)) := by
  exact joint_measurable (cdf_prod hK hd m)

theorem recalibrate_measurable (m n : ℝ) : Measurable (recalibrate K D m n) :=
  (sample_measurable hK hd n).comp
    ((coordinate_lipschitz 1).continuous.measurable.prodMk (cdf_joint hK hd m))

theorem recalibrate_map {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ) (m n : ℝ) :
    MeasurePreserving (recalibrate K D m n) (joint hK hd m hζ).val (joint hK hd n hζ).val := by
  have hr := recalibrate_measurable hK hd m n
  refine ⟨hr,?_⟩
  rw [joint_val,joint_val,Measure.map_map hr (sample_measurable hK hd m)]
  apply Measure.map_congr
  have hu : ∀ᵐ p ∂(ζ.prod unit), p.2 ∈ Ioo (0:ℝ) 1 :=
    (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioo).mp (by
      rw [show (ζ.prod unit).map Prod.snd = unit from Measure.snd_prod]
      exact unit_mem)
  filter_upwards [hu] with p hp
  simp only [Function.comp_apply,recalibrate,sample_recovery,sample_voltage,
    cdf_quantile hK hd _ _ hp]

theorem recalibrate_self (m : ℝ) (p : Plane) : recalibrate K D m m p = p := by
  have he := Function.leftInverse_invFun (cdf_strict hK hd m (p 1)).injective (p 0)
  change quantile K D m (p 1) (cdf (voltage K D m (p 1)) (p 0)) = p 0 at he
  simp only [recalibrate,sample,he,point_eta]

theorem recalibrate_mono (m : ℝ) (p : Plane) :
    Monotone (fun n => recalibrate K D m n p 0) := by
  intro x y hxy
  exact quantile_mono hK hd (sub_le_sub (mul_le_mul_of_nonneg_left hxy
    (by linarith : 0 ≤ K)) (le_refl (p 1))) _

theorem recalibrate_ge {m n : ℝ} (hm : m ≤ n) (p : Plane) :
    p 0 ≤ recalibrate K D m n p 0 := by
  simpa only [recalibrate_self hK hd] using recalibrate_mono hK hd m p hm

theorem recalibrate_le {m n : ℝ} (hm : n ≤ m) (p : Plane) :
    recalibrate K D m n p 0 ≤ p 0 := by
  simpa only [recalibrate_self hK hd] using recalibrate_mono hK hd m p hm

end KineticCanards.Gibbs
