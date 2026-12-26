module
public import Solution.DrivenDependence
public import Solution.BrownianMotion.Gaussian.BrownianMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A continuous, normalized driver on the nonnegative half-line. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace KineticCanards.Wiener
open Driven

abbrev Ω := ℝ≥0 → ℝ
abbrev P := gaussianLimit
abbrev normal := gaussianReal 0 1

def noise (D : ℝ) (ω : Ω) : Signal :=
  ⟨fun t => √(2*D) * (brownian t.toNNReal ω - brownian 0 ω),
    continuous_const.mul (((continuous_brownian ω).comp continuous_real_toNNReal).sub
      continuous_const)⟩

@[simp] theorem noise_zero (D : ℝ) (ω : Ω) : noise D ω 0 = 0 := by simp [noise]

theorem noise_sub (D : ℝ) (ω : Ω) (t s : ℝ) :
    noise D ω t - noise D ω s = √(2*D) * (brownian t.toNNReal ω - brownian s.toNNReal ω) := by
  simp only [noise, ContinuousMap.coe_mk]
  ring

@[fun_prop] theorem measurable_noise (D : ℝ) : Measurable (noise D) := by
  rw [ContinuousMap.measurable_iff_eval]
  exact fun t => measurable_const.mul
    ((measurable_brownian t.toNNReal).sub (measurable_brownian 0))

@[fun_prop] theorem measurable_value (D t : ℝ) : Measurable (fun ω => noise D ω t) :=
  (ContinuousMap.measurable_eval t).comp (measurable_noise D)

@[fun_prop] theorem measurable_noise_pair (D : ℝ) :
    Measurable (fun z : ℝ × Ω => noise D z.2 z.1) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t ω => noise D ω t)
    (fun ω => (noise D ω).continuous) (measurable_value D)

def increment (D s t : ℝ) (ω : Ω) := noise D ω t - noise D ω s

@[fun_prop] theorem measurable_inc (D s t : ℝ) : Measurable (increment D s t) :=
  (measurable_value _ _).sub (measurable_value _ _)

def scale (D s t : ℝ) := √(2*D*|t-s|)

theorem scale_nonneg (D s t : ℝ) : 0 ≤ scale D s t := sqrt_nonneg _

theorem increment_map {D s t : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P.map (increment D s t) = normal.map (fun z => scale D s t * z) := by
  have he : increment D s t = (fun x => √(2*D)*x) ∘ (brownian t.toNNReal - brownian s.toNNReal) :=
    funext (fun ω => noise_sub D ω t s)
  rw [he,← Measure.map_map (show Measurable (fun x : ℝ => √(2*D)*x) by fun_prop)
    ((measurable_brownian t.toNNReal).sub (measurable_brownian s.toNNReal)),
    show P = gaussianLimit from rfl, hasLaw_brownian_sub.map_eq,
    gaussianReal_map_const_mul,normal,gaussianReal_map_const_mul,mul_zero,mul_zero,mul_one]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mul,NNReal.coe_mk,coe_nndist,NNReal.dist_eq,scale,
    Real.coe_toNNReal _ ht,Real.coe_toNNReal _ hs,sq_sqrt (by positivity : 0 ≤ 2*D),
    sq_sqrt (by positivity : 0 ≤ 2*D*|t-s|)]

theorem normal_square : (∫ z, z^2 ∂normal) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable, integral_id_gaussianReal] at h
  simpa using h

theorem normal_integrable (n : ℕ) : Integrable (fun z => |z|^n) normal := by
  by_cases hn : n = 0
  · simp [hn]
  have h : MemLp id n normal := memLp_id_gaussianReal' _ (by finiteness)
  simpa only [Real.norm_eq_abs,id_eq] using h.integrable_norm_pow hn

variable {D s t : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (ht : 0 ≤ t)
include hD hs ht

theorem inc_memLp : MemLp (increment D s t) 2 P := by
  have h : MemLp id 2 (P.map (increment D s t)) := by
    rw [increment_map hD hs ht, normal, gaussianReal_map_const_mul]
    exact memLp_id_gaussianReal' _ (by norm_num)
  exact h.comp_of_map (measurable_inc D s t).aemeasurable

theorem inc_integral {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ ω, f (increment D s t ω) ∂P) = ∫ z, f (scale D s t * z) ∂normal := by
  rw [← integral_map (measurable_inc D s t).aemeasurable hf.aestronglyMeasurable,
    increment_map hD hs ht, integral_map (show Measurable (fun x : ℝ => scale D s t*x) by fun_prop).aemeasurable
      hf.aestronglyMeasurable]

theorem inc_square : (∫ ω, (increment D s t ω)^2 ∂P) = 2*D*|t-s| := by
  rw [inc_integral hD hs ht (f := fun z => z^2) (by fun_prop)]
  simp only [mul_pow]
  rw [integral_const_mul,normal_square,mul_one,scale,sq_sqrt (by positivity)]

end KineticCanards.Wiener
