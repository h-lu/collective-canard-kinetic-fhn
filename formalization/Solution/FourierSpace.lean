module
public import Solution.FourierTime
import Mathlib.Tactic.Ring

/-! Differentiation along affine intervals in frequency. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

def line (k l : Plane) (s : ℝ) := k + s • l

theorem dot_line (k l p : Plane) (s : ℝ) :
    dot (line k l s) p = dot k p + s*dot l p := by
  simp [dot,line]
  ring

theorem wave_deriv (v : ℝ) (k l p : Plane) (s : ℝ) :
    HasDerivAt (fun r => (v:ℂ)*osc (line k l r) p)
      (I*((↑(v*dot l p):ℂ)*osc (line k l s) p)) s := by
  have h : HasDerivAt (fun r => dot (line k l r) p) (dot l p) s := by
    simp only [dot_line]
    simpa using ((hasDerivAt_id' s).mul_const (dot l p)).const_add (dot k p)
  unfold osc
  convert ((h.ofReal_comp.mul_const I).cexp).const_mul (v:ℂ) using 1
  push_cast
  ring

variable (H : MomentFlow K b a ε D μ) (h : Mode V)
include H h

theorem freq_deriv (t : ℝ) (k l : Plane) (s : ℝ) :
    HasDerivAt (fun r => coeff μ V t (line k l r))
      (I*coeff μ (fun p => V p*dot l p) t (line k l s)) s := by
  have g := h.mul (dot_mode l)
  unfold coeff
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (F := fun r p => (V p:ℂ)*osc (line k l r) p)
    (F' := fun r p => I*((↑(V p*dot l p):ℂ)*osc (line k l r) p))
    (bound := fun p => |V p*dot l p|) univ_mem
    (Eventually.of_forall fun r => (int_wave H h t _).aestronglyMeasurable)
    (int_wave H h t _) ((int_wave H g t _).const_mul I).aestronglyMeasurable
    ?_ (g.integrable H.all t).abs (ae_of_all _ fun p r _ => wave_deriv _ _ _ p r)).2
  filter_upwards with p
  intro r _
  simp

theorem coeff_joint (k l : Plane) :
    Continuous (fun z : ℝ × ℝ => coeff μ V z.1 (line k l z.2)) := by
  obtain ⟨C,hC,hb⟩ := coeff_bound H (h.mul (dot_mode l))
  have lip (t : ℝ) : LipschitzWith (⟨C,hC⟩ : NNReal)
      (fun s => coeff μ V t (line k l s)) := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun s => (freq_deriv H h t k l s).differentiableAt)
    intro s
    rw [(freq_deriv H h t k l s).deriv]
    change ‖I*_‖ ≤ C
    simpa using hb t (line k l s)
  rw [continuous_iff_continuousAt]
  rintro ⟨t,s⟩
  have hd : Tendsto (fun z : ℝ × ℝ =>
      coeff μ V z.1 (line k l z.2) - coeff μ V z.1 (line k l s)) (𝓝 (t,s)) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun z => C*dist z.2 s) (fun z => ?_) ?_
    · rw [← dist_eq_norm_sub]
      exact (lip z.1).dist_le_mul _ _
    · simpa using (continuous_const.mul
        (continuous_snd.dist (continuous_const (y := s)))).tendsto (t,s) (f := fun z => C * dist z.2 s)
  have hc := hd.add ((coeff_cont_time H h (line k l s)).comp continuous_fst |>.tendsto (t,s))
  simpa [ContinuousAt,Function.comp_def] using hc

end KineticCanards.Transform
