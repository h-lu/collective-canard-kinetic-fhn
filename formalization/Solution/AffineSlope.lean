module
public import Solution.AffineTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A uniform slope estimate for compactly supported tests of a moving center. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable {μ ν : ProbabilityMeasure Plane} {γ : ProbabilityMeasure Duo}
variable {m n a c τ : ℝ}

variable {φ : Plane → ℝ} {F : ℝ → Plane} {s : ℝ} {p v : Plane}

open scoped NNReal

theorem test_slope {L : ℝ≥0} (hf : Test φ) (hL : LipschitzWith L (fderiv ℝ φ))
    (p v : Plane) (τ : ℝ) :
    |(φ (p+v)-φ p)/τ-D₁ φ p (τ⁻¹ • v)| ≤ L*‖v‖*‖τ⁻¹ • v‖ := by
  let g (s : ℝ) := φ (p+s • v)/τ-s*D₁ φ p (τ⁻¹ • v)
  let G (s : ℝ) := (fderiv ℝ φ (p+s • v)-fderiv ℝ φ p) (τ⁻¹ • v)
  have hg (s : ℝ) : HasDerivAt g (G s) s := by
    apply ((((Probe.test hf).along p v s).div_const τ).sub
      ((hasDerivAt_id' s).mul_const (D₁ φ p (τ⁻¹ • v)))).congr_deriv
    simp [G,D₁,div_eq_inv_mul,mul_sub]
  have h (s : ℝ) (hs : s ∈ seg) : |G s| ≤ L*‖v‖*‖τ⁻¹ • v‖ := by
    rw [← Real.norm_eq_abs]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply hL.norm_sub_le_of_le
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  convert! scalar_error hg h using 2
  simp only [g,one_smul,zero_smul,add_zero,zero_mul,sub_zero,one_mul]
  ring

theorem motion_slope (hf : Test φ) (hF : HasDerivAt F v s) :
    ∃ d : ℝ → ℝ, Tendsto d (𝓝[≠] s) (𝓝 0) ∧ ∀ t q,
      |(φ (F t+q)-φ (F s+q))/(t-s) - D₁ φ (F s+q) v| ≤ d t := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hf.compact.fderiv ℝ)
    (hf.smooth.fderiv_right (m := ∞) (by simp)) (by simp)
  obtain ⟨C,hC⟩ := hf.lip
  have hv := hasDerivAt_iff_tendsto_slope.mp hF
  have hp := hF.continuousAt.tendsto.mono_left
    (show 𝓝[≠] s ≤ 𝓝 s from nhdsWithin_le_nhds)
  refine ⟨fun t => L*‖F t-F s‖*‖slope F s t‖ + C*‖slope F s t-v‖,?_,fun t q => ?_⟩
  · simpa using ((((hp.sub_const (F s)).norm.const_mul (L:ℝ)).mul hv.norm).add
      ((hv.sub_const v).norm.const_mul (C:ℝ)))
  have hh := test_slope hf hL (F s+q) (F t-F s) (t-s)
  rw [show F s+q+(F t-F s) = F t+q by abel,← slope_def_module] at hh
  apply (abs_sub_le _ _ _).trans
  refine add_le_add hh ?_
  rw [D₁,D₁,← map_sub,← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hC) (norm_nonneg _))

variable {P : ℝ → ProbabilityMeasure Plane}

theorem Curve.uniform (H : Curve P) (hs : s ∈ middle) (hf : Probe φ)
    {A : ℝ → Plane → ℝ} (ha : ∀ t, Moderate (A t))
    {d : ℝ → ℝ} (hd : Tendsto d (𝓝[≠] s) (𝓝 0)) (he : ∀ t z, |A t z-φ z| ≤ d t) :
    Near (𝓝[≠] s) P A φ := by
  have hb := H.scale (Ioo_subset_Icc_self hs) (punctured hs) hf
  have h : Vanish (𝓝[≠] s) P (fun t z => A t z-φ z) := by
    refine ⟨d,hd,(Scale.scalar hb.full (isBigO_refl d _)).mono ?_ ?_⟩
    · exact Eventually.of_forall fun t => (ha t).sub hf.basic
    exact Eventually.of_forall fun t z => (he t z).trans (le_abs_self _)
  exact ⟨(h.bound.add hb).congr (Eventually.of_forall fun _ _ => sub_add_cancel ..),h⟩

theorem Curve.affine (H : Curve P) (hs : s ∈ middle) (hf : Test φ)
    (hF : HasDerivAt F v s) (L : Plane →L[ℝ] Plane) :
    Tangent P (fun t z => φ (F t+L z)) s (fun z => D₁ φ (F s+L z) v) := by
  have ha (t : ℝ) := (Probe.test hf).affine (F t) L
  have hg : Probe (fun z => D₁ φ (F s+L z) v) := (Probe.test (hf.diff v)).affine _ _
  obtain ⟨d,hd,he⟩ := motion_slope hf hF
  refine ⟨hg,?_,H.uniform hs hg ?_ hd (fun t z => he t (L z))⟩
  · obtain ⟨B,hB⟩ := hf.lip
    have hp := hF.continuousAt.tendsto.mono_left
      (show 𝓝[≠] s ≤ 𝓝 s from nhdsWithin_le_nhds)
    refine H.uniform hs (ha s) (fun t => (ha t).basic) (d := fun t => B*‖F t-F s‖)
      (by simpa using (hp.sub_const (F s)).norm.const_mul (B:ℝ)) ?_
    intro t z
    rw [← Real.norm_eq_abs]
    exact hB.norm_sub_le_of_le (by rw [add_sub_add_right_eq_sub])
  intro t
  simp only [div_eq_mul_inv]
  exact ((ha t).basic.sub (ha s).basic).mul (Moderate.const _)

end KineticCanards.Response
