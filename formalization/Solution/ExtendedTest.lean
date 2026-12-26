module
public import Solution.SteinFeedback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Passage from compact spatial tests to bounded smooth tests with
bounded first derivatives and a generator of at most quadratic growth. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KineticCanards
namespace Dual
open KineticCanards.Trunc

theorem tail_bound_affine (K b a ε D : ℝ) :
    ∃ B C : ℝ, ∀ m n p, tail K b a ε D |m| n p ≤ (B+C*|m|)*envelope p := by
  obtain ⟨B,hB⟩ := tail_bound K b a ε D 0
  obtain ⟨C,hC⟩ := bound_exists
  refine ⟨B,|K| * C,?_⟩
  intro m n p
  have hd : |dV (window n) p| ≤ C := by
    rw [window,separated_dV (cut_test n) (cut_test n),separated,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cut_le n _)).trans (hC.first n _)
  have he := (le_abs_self _).trans (hB n p)
  have hn := hC.nonneg
  have hf := mul_le_mul_of_nonneg_left
    (hd.trans (le_mul_of_one_le_right hn (one_le_envelope p))) (by positivity : 0 ≤ |K| * |m|)
  simp only [tail,abs_abs,abs_zero,mul_zero] at he ⊢
  linarith

variable {K b a ε D A L : ℝ} {V : Plane → ℝ}

theorem spatial_mask_limit (hv : Jet 1 A V) (K b a ε D m : ℝ) (p : Plane) :
    ∀ᶠ n in atTop, spatial K b a ε D m (mask n V) p = spatial K b a ε D m V p := by
  filter_upwards [window_eventually p,tail_eventually K b a ε D |m| p] with n hw ht
  have he := product_error n K b a ε D (m := m) le_rfl hv p
  rw [ht,mul_zero,abs_nonpos_iff,sub_eq_zero,mainOp,hw,mul_one] at he
  exact he

theorem mask_bound (hv : Jet 1 A V)
    (hl : ∀ p, |spatial K b a ε D 0 V p| ≤ L*envelope p) :
    ∃ B C : ℝ, ∀ m n p, |spatial K b a ε D m (mask n V) p| ≤ (B+C*|m|)*envelope p := by
  obtain ⟨B,C,h⟩ := tail_bound_affine K b a ε D
  refine ⟨L+A*B,A*|K|+A*C,?_⟩
  intro m n p
  have hj := hv.nonneg
  have he := (product_error n K b a ε D (m := m) le_rfl hv p).trans
    (mul_le_mul_of_nonneg_left (h m n p) hj)
  have hd : |dV V p| ≤ A*envelope p :=
    ((hv.diff axisV).le p).trans (le_mul_of_one_le_right hj (one_le_envelope p))
  have hf : |mainOp n K b a ε D m V p| ≤ (L + A*|K| * |m|)*envelope p := by
    rw [mainOp,abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (window_le _ _)).trans
    rw [spatial_split]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith [hl p,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ |K| * |m|)]
  rw [abs_le] at he hf ⊢
  constructor <;> linarith [he.1,he.2,hf.1,hf.2]

end Dual
open KineticCanards.Dual

theorem FP.extended {K b a ε D A L : ℝ} {V : Plane → ℝ} {I : Set ℝ} {μ : ℝ → Law}
    (hf : FP K b a ε D I μ) (hI : TimeDomain I) (hv : Jet 1 A V)
    (hl : ∀ p, |spatial K b a ε D 0 V p| ≤ L*envelope p) :
    EvolvesOn I (observable μ V) (applied K b a ε D (fun t => x (μ t)) μ V) ∧
    ∀ s ∈ I, ∀ t ∈ I,
      IntervalIntegrable (applied K b a ε D (fun t => x (μ t)) μ V) volume s t := by
  obtain ⟨B,C,h⟩ := mask_bound hv hl
  let W := fun t => B + C*|x (μ t)|
  have hw : ContinuousOn W I := continuousOn_const.add (continuousOn_const.mul hf.1.meanX.abs)
  have hm := fun n => mask_test n hv.smooth
  let F := fun n t => spatial K b a ε D (x (μ t)) (mask n V)
  have ha (t : ℝ) (_ : t ∈ I) :
      Tendsto (fun n => observable μ (mask n V) t) atTop (𝓝 (observable μ V t)) := by
    apply limit_expectation (μ t) (V := fun n => mask n V) (C := A) (fun n => (hm n).cont)
    · intro n p
      rw [mask,abs_mul]
      exact ((mul_le_of_le_one_right (abs_nonneg _) (window_le n p)).trans (hv.le p)).trans
        (le_mul_of_one_le_right hv.nonneg (one_le_envelope p))
    · intro p
      filter_upwards [window_eventually p] with n hn
      rw [mask,hn,mul_one]
  have hh := EvolvesOn.expectation_limit hI hf.1 (A := fun n => observable μ (mask n V))
    (V := F) (v := fun t => spatial K b a ε D (x (μ t)) V)
    (fun n => hf.evolves hI (hm n)) ha (fun n =>
      ((hm n).spatial_continuous hf.1 K b a ε D).aestronglyMeasurable hI.closed.measurableSet)
    (fun n t => ((hm n).spatial_test _ _ _ _ _ _).cont) hw
    (fun n t => h _ n) (fun t p => spatial_mask_limit hv K b a ε D _ p)
  refine ⟨hh.1,?_⟩
  intro s hs t ht
  have hsub := hI.interval.uIcc_subset hs ht
  apply IntervalIntegrable.mono_fun ((hw.mul hf.1.moment).mono hsub).intervalIntegrable
    (hh.2.mono_measure (Measure.restrict_mono (uIoc_subset_uIcc.trans hsub) le_rfl))
  refine ae_of_all _ fun r => ?_
  change ‖∫ p, spatial K b a ε D (x (μ r)) V p ∂(μ r).val‖ ≤ ‖W r * ∫ p, envelope p ∂(μ r).val‖
  apply le_trans _ (le_abs_self _)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((envelope_integrable _).const_mul _)
  refine ae_of_all _ fun p => ?_
  obtain ⟨n,hn⟩ := (spatial_mask_limit hv K b a ε D (x (μ r)) p).exists
  rw [← hn,Real.norm_eq_abs]
  exact h _ _ _

end KineticCanards
