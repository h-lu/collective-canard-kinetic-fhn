module
public import Solution.SmoothCriterion
import Mathlib.Tactic.Ring

/-! Inverse Fourier integrals and their first partial derivatives. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

def kernel (F : Symbol) (z : Domain) (k : Plane) :=
  F z.1 (rescale k) * osc (-(rescale k)) (point z.2.1 z.2.2)

def invert (F : Symbol) (z : Domain) := ∫ k, kernel F z k

def gradient (i : Fin 2) (F : Symbol) : Symbol :=
  fun t k => -I * coord i F t k

variable {F G : Symbol}

@[simp] theorem norm_kernel (F : Symbol) (z : Domain) (k : Plane) :
    ‖kernel F z k‖ = ‖F z.1 (rescale k)‖ := by simp [kernel]

theorem Rapid.grad (hf : Rapid F) (i : Fin 2) : Rapid (gradient i F) :=
  (hf.coordinate i).smul (R := ‖-I‖) continuous_const (fun _ => le_rfl)

theorem Rapid.kernel_cont (hf : Rapid F) (z : Domain) : Continuous (kernel F z) := by
  have hs : Continuous rescale := by unfold rescale; fun_prop
  exact ((hf.freq z.1).comp hs).mul (continuous_osc.comp (hs.neg.prodMk continuous_const))

theorem Rapid.integrable (hf : Rapid F) (z : Domain) : Integrable (kernel F z) := by
  obtain ⟨g,hg,hg'⟩ := hf.majorant
  exact hg.mono' (hf.kernel_cont z).aestronglyMeasurable
    (ae_of_all _ fun k => (norm_kernel F z k).le.trans (hg' z.1 k))

theorem Rapid.invert_cont (hf : Rapid F) : Continuous (invert F) := by
  obtain ⟨g,hg,hg'⟩ := hf.majorant
  apply continuous_of_dominated (bound := g) (fun z => (hf.integrable z).aestronglyMeasurable)
    (fun z => ae_of_all _ fun k => (norm_kernel F z k).le.trans (hg' z.1 k)) hg
  filter_upwards with k
  exact ((hf.time _).comp continuous_fst).mul (continuous_osc.comp
    (continuous_const.prodMk (point_continuous.comp continuous_snd)))

theorem deriv_invert (hf : Rapid F) (hg : Rapid G) (Z : ℝ → Domain)
    (r : ℝ) (hd : ∀ k s, HasDerivAt (fun u => kernel F (Z u) k) (kernel G (Z s) k) s) :
    HasDerivAt (fun s => invert F (Z s)) (invert G (Z r)) r := by
  obtain ⟨g,hg₀,hg'⟩ := hg.majorant
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (F := fun u => kernel F (Z u)) (F' := fun u => kernel G (Z u)) (bound := g)
    univ_mem (Eventually.of_forall fun u => (hf.integrable _).aestronglyMeasurable)
    (hf.integrable _) (hg.integrable _).aestronglyMeasurable
    ?_ hg₀ (ae_of_all _ fun p s _ => hd p s)).2
  exact ae_of_all _ fun k s _ => (norm_kernel G _ k).le.trans (hg' _ _)

theorem partial_time (hf : Rapid F) (hg : Rapid G)
    (hd : ∀ t k, HasDerivAt (fun u => F u k) (G t k) t) (z : Domain) :
    HasDerivAt (fun t => invert F (t,z.2)) (invert G z) z.1 :=
  deriv_invert hf hg (fun t => (t,z.2)) z.1 fun k s =>
    (hd s (rescale k)).mul_const (osc (-(rescale k)) (point z.2.1 z.2.2))

theorem kernel_deriv (F : Symbol) (p : ℝ → Plane) (s t : ℝ) (k : Plane) (i : Fin 2)
    (hd : HasDerivAt (fun u => dot (-(rescale k)) (p u)) (-rescale k i) s) :
    HasDerivAt (fun u => F t (rescale k) * osc (-(rescale k)) (p u))
      (gradient i F t (rescale k) * osc (-(rescale k)) (p s)) s := by
  unfold osc gradient coord
  convert (hd.ofReal_comp.mul_const I).cexp.const_mul (F t (rescale k)) using 1
  push_cast
  ring

theorem partial_voltage (hf : Rapid F) (z : Domain) :
    HasDerivAt (fun v => invert F (z.1,v,z.2.2)) (invert (gradient 0 F) z) z.2.1 := by
  apply deriv_invert hf (hf.grad 0) (fun v => (z.1,v,z.2.2)) z.2.1
  intro k s
  apply kernel_deriv F (fun v => point v z.2.2)
  simp only [dot,PiLp.neg_apply,point_zero,point_one]
  simpa using ((hasDerivAt_id' s).const_mul (-rescale k 0)).add_const (-rescale k 1*z.2.2)

theorem partial_recovery (hf : Rapid F) (z : Domain) :
    HasDerivAt (fun w => invert F (z.1,z.2.1,w)) (invert (gradient 1 F) z) z.2.2 := by
  apply deriv_invert hf (hf.grad 1) (fun w => (z.1,z.2.1,w)) z.2.2
  intro k s
  apply kernel_deriv F (point z.2.1)
  simp only [dot,PiLp.neg_apply,point_zero,point_one]
  simpa using ((hasDerivAt_id' s).const_mul (-rescale k 1)).const_add (-rescale k 0*z.2.1)

end KineticCanards.Transform
