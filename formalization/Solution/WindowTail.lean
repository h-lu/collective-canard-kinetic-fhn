module
public import Solution.DualStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cutoff errors are paid in terms of a single nonnegative observable,
independent of the backward test. The weighted derivative of the cutoff
absorbs one power of voltage in the cubic drift. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace KineticCanards.Dual
open KineticCanards.Trunc

def tail (K b a ε D M : ℝ) (n : ℕ) (p : Plane) :=
  |spatial K b a ε D 0 (window n) p| + (|K| * |M| + 2*|D|) * |dV (window n) p|

theorem tail_nonneg (K b a ε D M : ℝ) (n : ℕ) (p : Plane) :
    0 ≤ tail K b a ε D M n p := by unfold tail; positivity

theorem tail_int (K b a ε D M : ℝ) (n : ℕ) (q : Law) : Integrable (tail K b a ε D M n) q.val :=
  (((window_test n).spatial_test _ _ _ _ _ _).integrable _).abs.add
    ((((window_test n).diff _).integrable _).abs.const_mul _)

theorem abs_lip {V : Plane → ℝ} {L : ℝ≥0} (h : LipschitzWith L V) :
    LipschitzWith L (fun p => |V p|) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have he := h.dist_le_mul p q
  rw [Real.dist_eq] at he ⊢
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans he

theorem tail_lip (K b a ε D M : ℝ) (n : ℕ) : ∃ L, LipschitzWith L (tail K b a ε D M n) := by
  obtain ⟨R,hR⟩ := ((window_test n).spatial_test K b a ε D 0).lip
  let C := |K| * |M| + 2*|D|
  have hc : 0 ≤ C := by unfold C; positivity
  obtain ⟨S,hS⟩ := (((window_test n).diff (point 1 0)).mul
    (ψ := fun _ => C) contDiff_const).lip
  have he := (abs_lip hR).add (abs_lip hS)
  simp only [abs_mul,abs_of_nonneg hc] at he
  exact ⟨_,he⟩

theorem tail_bound (K b a ε D M : ℝ) :
    ∃ C : ℝ, ∀ n p, |tail K b a ε D M n p| ≤ C * envelope p := by
  obtain ⟨C,hC⟩ := bound_exists
  let B := (((2+|K| * (1+|(0:ℝ)|))*C+C)*1 + |ε| * (1+|a|+|b|)*C) + |D| * (C*1)
  refine ⟨B+(|K| * |M| + 2*|D|)*C,?_⟩
  intro n p
  have he := separated_cut_bound hC (cut_test n) (cut_le n) (hC.first n)
    K b a ε D 0 p n
  have hd : |dV (window n) p| ≤ C := by
    rw [window,separated_dV (cut_test n) (cut_test n),separated,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cut_le n _)).trans (hC.first n _)
  rw [abs_of_nonneg (tail_nonneg _ _ _ _ _ _ _ _),tail,add_mul B]
  refine add_le_add he ?_
  have hn := hC.nonneg
  refine le_trans (mul_le_mul_of_nonneg_left hd (by positivity)) ?_
  exact le_mul_of_one_le_right (by positivity) (one_le_envelope p)

theorem window_eventually (p : Plane) : ∀ᶠ n in atTop, window n p = 1 := by
  filter_upwards [eventually_cut (p 0),eventually_cut (p 1)] with n hv hw
  simp only [window,separated,hv.1,hw.1,one_mul]

theorem tail_eventually (K b a ε D M : ℝ) (p : Plane) :
    ∀ᶠ n in atTop, tail K b a ε D M n p = 0 := by
  filter_upwards [eventually_cut (p 0),eventually_cut (p 1)] with n hv hw
  rw [tail,window,separated_spatial (cut_test n) (cut_test n),
    separated_dV (cut_test n) (cut_test n)]
  simp [separated,hv.2.1,hv.2.2,hw.2.1]

theorem tail_cont (K b a ε D M : ℝ) (n : ℕ) {μ : ℝ → Law} {I : Set ℝ} (hc : lawContinuous I μ) :
    ContinuousOn (observable μ (tail K b a ε D M n)) I := by
  obtain ⟨_,h⟩ := tail_lip K b a ε D M n
  exact hc.observable h

theorem tail_limit (K b a ε D M : ℝ) {μ : ℝ → Law} (hc : lawContinuous (Ici 0) μ)
    {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n => ∫ s in (0:ℝ)..T, observable μ (tail K b a ε D M n) s) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := tail_bound K b a ε D M
  have hs : uIcc 0 T ⊆ Ici (0:ℝ) := by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
  have hh := uIoc_subset_uIcc.trans hs
  have hz : (∫ _r in (0:ℝ)..T, (0:ℝ)) = 0 := intervalIntegral.integral_zero
  conv_rhs => rw [← hz]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := atTop (α := ℕ)) (fun t => C * ∫ p, envelope p ∂(μ t).val) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => ((tail_cont _ _ _ _ _ _ n hc).mono hh).aestronglyMeasurable
      measurableSet_uIoc
  · refine Eventually.of_forall fun n => ae_of_all _ fun s _ => ?_
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((envelope_integrable _).const_mul _)
      (ae_of_all _ (hC n))
  · exact ((continuousOn_const.mul hc.moment).mono hs).intervalIntegrable
  · refine ae_of_all _ fun s _ => ?_
    have ht := limit_expectation (μ s) (fun n => (tail_lip K b a ε D M n).choose_spec.continuous)
      hC (v := fun _ => 0) (tail_eventually K b a ε D M)
    simpa only [integral_zero,observable] using ht

end KineticCanards.Dual
