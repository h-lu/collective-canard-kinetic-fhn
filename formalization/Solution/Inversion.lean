module
public import Solution.WaveSmooth
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.Ring

/-! Pairing the inverse transform with a Schwartz test identifies the
actual law. The 2π in rescale matches the normalization of volume. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

open scoped FourierTransform

def characteristic (q : Law) (k : Plane) : ℂ := ∫ p, osc (rescale k) p ∂q.val

theorem char_eq (μ : ℝ → Law) (t : ℝ) (k : Plane) :
    coeff μ (fun _ => 1) t (rescale k) = characteristic (μ t) k := by
  simp [coeff,characteristic]

theorem dot_inner (k p : Plane) : dot k p = inner ℝ k p := by
  simp [dot,PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

theorem osc_neg (k p : Plane) :
    osc (-rescale k) p = Complex.exp ((↑(-2*π*inner ℝ p k))*I) := by
  rw [osc,dot_inner,rescale,inner_neg_left,real_inner_smul_left,real_inner_comm p k]
  congr 3
  ring

theorem osc_pos (k p : Plane) :
    osc (rescale k) p = Complex.exp ((↑(2*π*inner ℝ k p))*I) := by
  rw [osc,dot_inner,rescale,real_inner_smul_left]

theorem swap (ν : Measure Plane) [SFinite ν] {F G : Plane → ℂ}
    (hf : Continuous F) (hg : Continuous G) (hi : Integrable F) (hj : Integrable G ν)
    {e : Plane → Plane} (he : Continuous e) :
    (∫ p, (∫ k, F k * osc (e k) p) * G p ∂ν) =
      ∫ k, F k * ∫ p, osc (e k) p * G p ∂ν := by
  simp_rw [← integral_mul_const,← integral_const_mul,mul_assoc]
  apply integral_integral_swap
  apply (hj.norm.mul_prod hi.norm).mono'
  · exact ((hf.comp continuous_snd).mul ((continuous_osc.comp
      ((he.comp continuous_snd).prodMk continuous_fst)).mul
      (hg.comp continuous_fst))).aestronglyMeasurable
  · filter_upwards with p
    simp [Function.uncurry,mul_comm]

theorem fourier_pairing {F : Plane → ℂ} (hf : Continuous F) (hi : Integrable F)
    (g : SchwartzMap Plane ℂ) :
    (∫ p, (∫ k, F k * osc (-rescale k) p) * g p) = ∫ k, F k * 𝓕 g k := by
  rw [swap volume hf g.continuous hi g.integrable (e := fun k => -rescale k)
    (by unfold rescale; fun_prop)]
  simp only [SchwartzMap.fourier_coe,Real.fourier_eq',osc_neg,smul_eq_mul]

theorem inverse_pairing (q : Law) (g : SchwartzMap Plane ℂ) :
    (∫ p, g p ∂q.val) = ∫ k, characteristic q k * 𝓕 g k := by
  let : IsProbabilityMeasure q.val := q.property.1
  have hh := swap q.val (𝓕 g).continuous (continuous_const (y := (1:ℂ)))
    (𝓕 g).integrable (integrable_const _) (e := rescale) (by unfold rescale; fun_prop)
  have he (p : Plane) : (∫ k, 𝓕 g k * osc (rescale k) p) = g p := by
    calc
      _ = (𝓕⁻ (𝓕 g) : SchwartzMap Plane ℂ) p := by
        simp only [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',osc_pos,smul_eq_mul,mul_comm]
      _ = _ := by simp
  simp only [he,mul_one] at hh
  rw [hh]
  simp only [characteristic,mul_comm]

def inverseLaw (μ : ℝ → Law) (t : ℝ) (p : Plane) :=
  invert (coeff μ (fun _ => 1)) (t,p 0,p 1)

theorem pair_law (hr : Rapid (coeff μ (fun _ => 1))) (t : ℝ) (g : SchwartzMap Plane ℂ) :
    (∫ p, inverseLaw μ t p * g p) = (∫ p, g p ∂(μ t).val) := by
  have he : characteristic (μ t) = fun k => coeff μ (fun _ => 1) t (rescale k) :=
    funext fun k => (char_eq μ t k).symm
  have hc : Continuous (characteristic (μ t)) := by
    rw [he]
    exact (hr.freq t).comp (by unfold rescale; fun_prop)
  have hi : Integrable (characteristic (μ t)) := by
    obtain ⟨u,hu,hh⟩ := hr.majorant
    exact hu.mono' hc.aestronglyMeasurable (ae_of_all _ fun k => by rw [he]; exact hh t k)
  rw [inverse_pairing,← fourier_pairing hc hi]
  simp only [inverseLaw,invert,kernel,point_eta,char_eq]

end KineticCanards.Transform
