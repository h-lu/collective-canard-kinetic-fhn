module
public import Solution.PastMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Mean algebra and uniform bounds on the voltage feedback. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open scoped ENNReal
variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable {μ : ProbabilityMeasure E} {ν : ι → ProbabilityMeasure E} {f g : E → ℝ} {B : ℝ}


theorem Full.val (h : Full μ) (hf : Moderate f) : Integrable f μ.toMeasure := h.int hf.cont hf.poly

section
omit [NormedAddCommGroup E] [BorelSpace E]
theorem mean_congr (μ : ProbabilityMeasure E) (he : ∀ p, f p = g p) :
    mean μ f = mean μ g := congrArg (mean μ) (funext he)

theorem mean_abs (μ : ProbabilityMeasure E) (f : E → ℝ) :
    |mean μ f| ≤ mean μ (fun p => |f p|) := abs_integral_le_integral_abs

@[simp] theorem mean_const (μ : ProbabilityMeasure E) (a : ℝ) : mean μ (fun _ => a) = a := by
  simp [mean]

theorem mean_mul (μ : ProbabilityMeasure E) (a : ℝ) (f : E → ℝ) :
    mean μ (fun p => a*f p) = a*mean μ f := integral_const_mul _ _

theorem mean_mul' (μ : ProbabilityMeasure E) (f : E → ℝ) (a : ℝ) :
    mean μ (fun p => f p*a) = mean μ f*a := integral_mul_const _ _

theorem mean_neg (μ : ProbabilityMeasure E) (f : E → ℝ) :
    mean μ (fun p => -f p) = -mean μ f := integral_neg _

theorem mean_div (μ : ProbabilityMeasure E) (f : E → ℝ) (a : ℝ) :
    mean μ (fun p => f p/a) = mean μ f/a := by simp only [div_eq_inv_mul,mean_mul]

end

theorem Full.add (h : Full μ) (hf : Moderate f) (hg : Moderate g) :
    mean μ (fun p => f p+g p) = mean μ f+mean μ g :=
  integral_add (h.val hf) (h.val hg)

theorem Full.sub (h : Full μ) (hf : Moderate f) (hg : Moderate g) :
    mean μ (fun p => f p-g p) = mean μ f-mean μ g :=
  integral_sub (h.val hf) (h.val hg)

theorem Full.mono (h : Full μ) (hf : Moderate f) (hg : Moderate g) (he : ∀ p, f p ≤ g p) :
    mean μ f ≤ mean μ g := integral_mono (h.val hf) (h.val hg) he

omit [MeasurableSpace E] [BorelSpace E] in
theorem Moderate.abs (hf : Moderate f) : Moderate (fun p => |f p|) :=
  hf.of_le hf.cont.abs (fun p => by simp)

omit [MeasurableSpace E] [BorelSpace E] in
theorem Probe.linear [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) : Probe L := by
  have he : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.fderiv
  refine ⟨L.contDiff,linear_bound L,?_,?_⟩
  · simp only [D₁,he]; exact Moderate.identity.snd.comp (linear_bound L)
  simp only [D₂,he,fderiv_fun_const]
  exact Moderate.const (E := E × E) (0:ℝ)

def axis (i : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 _ i
def U (p : Plane) := p 0
def V (p : Plane) := p 1
theorem probeU : Probe U := Probe.linear (axis 0)
theorem probeV : Probe V := Probe.linear (axis 1)

def ceiling (n : ℕ) := (n.factorial:ℝ)*2*budget
theorem ceiling_pos (n : ℕ) : 0 < ceiling n := by
  have hh : 0 < budget := by linarith [budget_lower]
  unfold ceiling; positivity

namespace Costs
variable {μ : ProbabilityMeasure Plane} (H : Costs r μ)
include H

theorem voltage (n : ℕ) : mean μ (fun p => |Response.U p|^n) ≤ ceiling n := by
  have hi := H.full.val (probeU.basic.abs.pow n)
  refine le_trans (integral_mono hi (H.U.1.const_mul ((n.factorial:ℝ)*2))
    (fun p => real_moment (Response.U p) n)) ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left H.U.2 (by positivity)

theorem recovery (hr : 0 < r) (n : ℕ) : mean μ (fun p => |r*Response.V p|^n) ≤ 4^n*ceiling n := by
  have hi := H.full.val (((Moderate.const r).mul probeV.basic).abs.pow n)
  have hx (p : Plane) : |r*Response.V p|^n ≤ (4^n*((n.factorial:ℝ)*2))*vCost r p := by
    have he : |r*Response.V p| = 4*|vscale r*p 1/4| := by
      rw [vscale,ite_eq_right hr.ne',abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),Response.V]
      ring
    rw [he,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (real_moment _ n) (by positivity)
  refine le_trans (integral_mono hi (H.V.1.const_mul (4^n*((n.factorial:ℝ)*2))) hx) ?_
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H.V.2 (by positivity)) (by positivity)

theorem cubic_le (x σ : ℝ) :
    |mean μ (cubic σ x)| ≤ |x| * ceiling 2+|σ/3| * ceiling 3 := by
  have hu := probeU.basic
  have he : cubic σ x = fun p => -x*Response.U p^2-σ/3*Response.U p^3 := rfl
  rw [he,H.full.sub ((Moderate.const _).mul (hu.pow 2)) ((Moderate.const _).mul (hu.pow 3)),
    mean_mul,mean_mul]
  have ha (n : ℕ) : |mean μ (fun p => Response.U p^n)| ≤ ceiling n :=
    (mean_abs ..).trans (by simp only [abs_pow]; exact H.voltage n)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_neg]
  gcongr <;> exact ha _

end Costs
end KineticCanards.Response
