module
public import Solution.Modes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Higher moment bounds allow the generator identity for unbounded
polynomials and modes, including their polynomial products. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards
open Moments KineticCanards.Dual KineticCanards.Trunc

variable {μ : ℝ → Law} {V : Plane → ℝ} {K b a ε D : ℝ}

structure MomentFlow (K b a ε D : ℝ) (μ : ℝ → Law) : Prop where
  equation : FP K b a ε D univ μ
  all : UniformMoments μ
  bound : ∃ M : ℝ, ∀ t, |x (μ t)| ≤ M

theorem Mode.bound (h : Mode V) (hm : UniformMoments μ) :
    ∃ C ≥ 0, ∀ t, Integrable V (μ t).val ∧ (∫ p, |V p| ∂(μ t).val) ≤ C := by
  obtain ⟨n,B,hB,hb⟩ := h.growth (ι := Unit)
  obtain ⟨C,hC,hc⟩ := hm n
  refine ⟨B*C,by positivity,fun t => ?_⟩
  have hi := (hc t).1.const_mul B
  have hj : Integrable V (μ t).val :=
    hi.mono' h.smooth.continuous.aestronglyMeasurable (ae_of_all _ (hb ()))
  refine ⟨hj,(integral_mono hj.abs hi (hb ())).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hc t).2 hB

theorem Mode.integrable (h : Mode V) (hm : UniformMoments μ) (t : ℝ) :
    Integrable V (μ t).val := (h.bound hm).choose_spec.2 t |>.1

theorem mask_growth (h : Mode V) {m : ℝ → ℝ} {M : ℝ} (hm : ∀ t, |m t| ≤ M) :
    Growth (fun i : ℕ × ℝ => fun p => spatial K b a ε D (m i.2) (mask i.1 V) p) := by
  have hv : Growth (fun i : ℕ × ℝ => fun p => spatial K b a ε D (m i.2) V p) := by
    simp_rw [fun i => spatial_split K b a ε D (m i) V]
    exact (h.op K b a ε D 0).growth.add
      (((Growth.const K).mul (Growth.bounded (F := fun i : ℕ × ℝ => fun _ => m i.2) (C := M) (fun i _ => hm i.2))).mul h.dv.growth)
  have hd : Growth (fun i : ℕ × ℝ => fun p => dV (window i.1) p) := by
    obtain ⟨C,hc⟩ := bound_exists
    apply Growth.bounded (C := C)
    intro i p
    rw [window,separated_dV (cut_test _) (cut_test _),separated,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cut_le _ _)).trans (hc.first _ _)
  have hw : Growth (fun i : ℕ × ℝ => spatial K b a ε D (m i.2) (window i.1)) := by
    obtain ⟨C,hC⟩ := tail_bound K b a ε D M
    refine ⟨1,|C|,abs_nonneg _,?_⟩
    intro i p
    rw [pow_one]
    have ht := tail_dominates i.1 K b a ε D (hm i.2) p
    apply (le_add_of_nonneg_right (by positivity : 0 ≤ 2*|D| * |dV (window i.1) p|)).trans
    exact ((ht.trans (le_abs_self _)).trans (hC _ _)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (envelope_pos p).le)
  unfold mask
  simp_rw [fun n t => spatial_product K b a ε D t h.smooth (window_test n).smooth]
  exact ((hv.mul (Growth.bounded (fun i p => window_le i.1 p))).add
      (h.growth.mul hw)).add (((Growth.const (2*D)).mul h.dv.growth).mul hd)

theorem masked_eventually (h : Mode V) (K b a ε D m : ℝ) (p : Plane) :
    ∀ᶠ n in atTop, spatial K b a ε D m (mask n V) p = spatial K b a ε D m V p := by
  filter_upwards [window_eventually p,tail_eventually K b a ε D |m| p] with n hw ht
  have hh := tail_dominates n K b a ε D (m := m) le_rfl p
  rw [ht] at hh
  have hi : 0 ≤ 2*|D| * |dV (window n) p| := by positivity
  have hz := abs_nonpos_iff.mp (by linarith :
    |spatial K b a ε D m (window n) p| ≤ 0)
  have hj : 2*D*dV (window n) p = 0 := by
    rw [← abs_eq_zero,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg (spatial K b a ε D m (window n) p)]
  unfold mask
  rw [spatial_product _ _ _ _ _ _ h.smooth (window_test _).smooth,hw,hz,
    mul_right_comm (2*D),hj]
  ring

theorem growth_limit {F : ℕ → Plane → ℝ} (hm : UniformMoments μ) (t : ℝ)
    (hc : ∀ n, Continuous (F n)) (hg : Growth F)
    (hv : ∀ p, ∀ᶠ n in atTop, F n p = V p) :
    Tendsto (fun n => ∫ p, F n p ∂(μ t).val) atTop (𝓝 (∫ p, V p ∂(μ t).val)) := by
  obtain ⟨k,C,_,hC⟩ := hg
  obtain ⟨B,_,hB⟩ := hm k
  exact tendsto_integral_of_dominated_convergence _ (fun n => (hc n).aestronglyMeasurable)
    ((hB t).1.const_mul C) (fun n => ae_of_all _ (hC n))
    (ae_of_all _ fun p => EventuallyEq.tendsto (hv p))

end KineticCanards
