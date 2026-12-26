module
public import Solution.Wiener
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moment control on the product of a compact time interval with the noise space. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace KineticCanards.Wiener
open Driven

theorem inc_moment {D s t : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) :
    (∫ ω, |increment D s t ω|^k ∂P) = scale D s t ^ k * ∫ z, |z|^k ∂normal := by
  rw [inc_integral hD hs ht (f := fun z => |z|^k) (by fun_prop)]
  simp only [abs_mul,abs_of_nonneg (scale_nonneg _ _ _),mul_pow,integral_const_mul]

theorem inc_integrable {D s t : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) :
    Integrable (fun ω => |increment D s t ω|^k) P := by
  have hf : Measurable (fun z : ℝ => |z|^k) := by fun_prop
  apply (integrable_map_measure hf.aestronglyMeasurable (measurable_inc D s t).aemeasurable).mp
  rw [increment_map hD hs ht]
  apply (integrable_map_measure hf.aestronglyMeasurable
    (show Measurable (fun z : ℝ => scale D s t * z) by fun_prop).aemeasurable).mpr
  simpa only [Function.comp_def,abs_mul,mul_pow] using
    (normal_integrable k).const_mul (|scale D s t|^k)

@[simp] theorem inc_from_zero (D t : ℝ) : increment D 0 t = fun ω => noise D ω t := by
  ext ω
  simp [increment]

theorem noise_memLp {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) :
    MemLp (fun ω => noise D ω t) 2 P := by
  rw [← inc_from_zero]
  exact inc_memLp hD le_rfl ht

theorem product_moment {D : ℝ} (hD : 0 ≤ D) (T : ℝ) (k : ℕ) :
    Integrable (fun z : ℝ × Ω => |noise D z.2 z.1|^k) ((volume.restrict (Icc 0 T)).prod P) := by
  have hm : Measurable (fun z : ℝ × Ω => |noise D z.2 z.1|^k) :=
    (continuous_abs.measurable.comp (measurable_noise_pair D)).pow_const _
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_
    simpa only [inc_from_zero] using inc_integrable hD le_rfl ht.1 k
  · have hc : Continuous (fun t => scale D 0 t ^ k * ∫ z, |z|^k ∂normal) := by
      unfold scale
      fun_prop
    apply (hc.continuousOn.integrableOn_Icc (a := 0) (b := T)).congr
    refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_
    simp only [Real.norm_eq_abs,abs_pow,abs_abs]
    exact (inc_moment hD le_rfl ht.1 k).symm.trans (by rw [inc_from_zero])

theorem product_power {D : ℝ} (hD : 0 ≤ D) (T : ℝ) (k : ℕ) :
    MemLp (fun z : ℝ × Ω => (noise D z.2 z.1)^k) 2 ((volume.restrict (Icc 0 T)).prod P) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((measurable_noise_pair D).pow_const k).aestronglyMeasurable).mpr
  simpa only [Real.norm_eq_abs,abs_pow,pow_mul] using product_moment hD T (k*2)

theorem vector_integrable (K b a ε : ℝ) (m : Signal) {D : ℝ} (hD : 0 ≤ D) (T : ℝ) :
    Integrable (fun z : ℝ × Ω => ‖vector K b a ε m (noise D z.2) z.1 0‖^2)
      ((volume.restrict (Icc 0 T)).prod P) := by
  let μ := volume.restrict (Icc (0:ℝ) T)
  have hm : MemLp m 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm m.continuous.aestronglyMeasurable).mpr
    exact (m.continuous.norm.pow 2).continuousOn.integrableOn_Icc
  have hg : MemLp (fun z : ℝ × Ω => noise D z.2 z.1) 2 (μ.prod P) := by
    simpa only [pow_one] using product_power hD T 1
  have hu := (((hm.comp_fst P).const_mul K).sub (hg.const_mul (K-1))).sub
    ((product_power hD T 3).const_mul (3:ℝ)⁻¹)
  have hv := (hg.add (memLp_const a)).const_mul ε
  have hx := point_memLp hu hv
  have hi := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx
  simpa only [vector,drift,Gibbs.force,PiLp.zero_apply,zero_add,sub_zero,mul_zero,div_eq_inv_mul,
    Pi.sub_apply,Pi.add_apply,μ] using hi

theorem envelope_integrable (K b a ε : ℝ) (m : Signal) {D : ℝ} (hD : 0 ≤ D) (T : ℝ) :
    Integrable (fun ω => ∫ s in Icc 0 T, ‖vector K b a ε m (noise D ω) s 0‖^2) P :=
  (vector_integrable K b a ε m hD T).integral_prod_right

end KineticCanards.Wiener
