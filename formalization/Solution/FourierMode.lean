module
public import Solution.MomentFlow
import Mathlib.Tactic.Ring

/-! Characteristic functions weighted by elements of the moment algebra. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

def dot (k p : Plane) : ℝ := k 0*p 0 + k 1*p 1

def osc (k p : Plane) : ℂ := Complex.exp ((dot k p : ℂ)*I)

def coeff (μ : ℝ → Law) (V : Plane → ℝ) (t : ℝ) (k : Plane) : ℂ :=
  ∫ p, (V p : ℂ)*osc k p ∂(μ t).val

theorem dot_mode (k : Plane) : Mode (dot k) :=
  ((Mode.const (k 0)).mul (Mode.coord 0)).add ((Mode.const (k 1)).mul (Mode.coord 1))

theorem dot_diff (k e : Plane) : partialAt e (dot k) = fun _ => dot k e := by
  unfold dot
  rw [partial_add (((Mode.const _).mul (Mode.coord 0)).smooth)
    (((Mode.const _).mul (Mode.coord 1)).smooth),
    partial_mul (Mode.const _).smooth (Mode.coord 0).smooth,
    partial_mul (Mode.const _).smooth (Mode.coord 1).smooth,
    Mode.diff_const,Mode.diff_const,Mode.diff_coord,Mode.diff_coord]
  simp

@[simp] theorem norm_osc (k p : Plane) : ‖osc k p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[fun_prop] theorem continuous_osc : Continuous (fun z : Plane × Plane => osc z.1 z.2) := by
  unfold osc dot
  fun_prop

theorem osc_split (k p : Plane) :
    osc k p = ↑(cos (dot k p)) + ↑(sin (dot k p))*I := by
  simp [osc,Complex.exp_mul_I]

variable (H : MomentFlow K b a ε D μ) (h : Mode V)
include H h

theorem int_wave (t : ℝ) (k : Plane) :
    Integrable (fun p => (V p : ℂ)*osc k p) (μ t).val := by
  refine (h.integrable H.all t).abs.mono'
    (((Complex.continuous_ofReal.comp h.smooth.continuous).mul (continuous_osc.comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable) ?_
  filter_upwards with p
  simp

theorem coeff_split (t : ℝ) (k : Plane) :
    coeff μ V t k = (observable μ (fun p => V p * cos (dot k p)) t : ℂ) +
      (observable μ (fun p => V p * sin (dot k p)) t : ℂ)*I := by
  have hc := (h.mul (dot_mode k).cos).integrable H.all t
  have hs := (h.mul (dot_mode k).sin).integrable H.all t
  unfold observable coeff
  rw [← integral_complex_ofReal,← integral_complex_ofReal,← integral_mul_const,
    ← integral_add hc.ofReal (hs.ofReal.mul_const _)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [osc_split,Complex.ofReal_mul]
  ring

theorem coeff_bound : ∃ C ≥ 0, ∀ t k, ‖coeff μ V t k‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.bound H.all
  refine ⟨C,hC,fun t k => le_trans (norm_integral_le_integral_norm _) ?_⟩
  simpa using (hb t).2

theorem coeff_cont_time (k : Plane) : Continuous (fun t => coeff μ V t k) := by
  simp_rw [coeff_split H h]
  exact (Complex.continuous_ofReal.comp (H.continuous (h.mul (dot_mode k).cos))).add
    ((Complex.continuous_ofReal.comp (H.continuous (h.mul (dot_mode k).sin))).mul continuous_const)

theorem coeff_cont_freq (t : ℝ) : Continuous (coeff μ V t) := by
  apply continuous_of_dominated (bound := fun p => |V p|)
    (fun k => (int_wave H h t k).aestronglyMeasurable) _ (h.integrable H.all t).abs
  · filter_upwards with p
    exact continuous_const.mul (continuous_osc.comp (continuous_id.prodMk continuous_const))
  · intro k
    filter_upwards with p
    simp

end KineticCanards.Transform
