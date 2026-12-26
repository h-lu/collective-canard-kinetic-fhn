module
public import Solution.WeakTime
public import Solution.Observables
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Euclidean coordinates for the weak generator and compact smooth spatial tests. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace KineticCanards

def point (v w : ℝ) : Plane := !₂[v,w]

@[simp] theorem point_zero (v w : ℝ) : point v w 0 = v := rfl
@[simp] theorem point_one (v w : ℝ) : point v w 1 = w := rfl

@[simp] theorem point_eta (p : Plane) : point (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp

@[fun_prop] theorem point_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => point p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp <;> fun_prop

@[fun_prop] theorem point_continuous : Continuous (fun p : ℝ × ℝ => point p.1 p.2) :=
  point_smooth.continuous

theorem hasDeriv_voltage (v w : ℝ) : HasDerivAt (fun r => point r w) (point 1 0) v := by
  have he : (fun r => point r w) = fun r : ℝ => r • point 1 0 + point 0 w := by
    ext r i
    fin_cases i <;> simp
  rw [he]
  simpa only [one_smul] using ((hasDerivAt_id' v).smul_const (point 1 0)).add_const (point 0 w)

theorem hasDeriv_recovery (v w : ℝ) : HasDerivAt (point v) (point 0 1) w := by
  have he : point v = fun r : ℝ => r • point 0 1 + point v 0 := by
    ext r i
    fin_cases i <;> simp
  rw [he]
  simpa only [one_smul] using ((hasDerivAt_id' w).smul_const (point 0 1)).add_const (point v 0)

def partialAt (e : Plane) (V : Plane → ℝ) (p : Plane) : ℝ := fderiv ℝ V p e

abbrev dV := partialAt (point 1 0)
abbrev dW := partialAt (point 0 1)

theorem partial_smooth {V : Plane → ℝ} (h : ContDiff ℝ ∞ V) (e : Plane) :
    ContDiff ℝ ∞ (partialAt e V) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem dV_slice {V : Plane → ℝ} (h : ContDiff ℝ ∞ V) (v w : ℝ) :
    deriv (fun u => V (point u w)) v = dV V (point v w) :=
  (((h.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt v (hasDeriv_voltage v w)).deriv

theorem dW_slice {V : Plane → ℝ} (h : ContDiff ℝ ∞ V) (v w : ℝ) :
    deriv (fun u => V (point v u)) w = dW V (point v w) :=
  (((h.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt w (hasDeriv_recovery v w)).deriv

theorem dVV_slice {V : Plane → ℝ} (h : ContDiff ℝ ∞ V) (v w : ℝ) :
    deriv (deriv (fun u => V (point u w))) v = dV (dV V) (point v w) := by
  rw [show deriv (fun u => V (point u w)) = fun u => dV V (point u w)
      from funext fun u => dV_slice h u w, dV_slice (partial_smooth h _)]

structure Test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ V
  compact : HasCompactSupport V

namespace Test
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ ψ : E → ℝ}

theorem cont (h : Test φ) : Continuous φ := h.smooth.continuous

theorem add (h : Test φ) (g : Test ψ) : Test (fun p => φ p + ψ p) :=
  ⟨h.smooth.add g.smooth, h.compact.add g.compact⟩

theorem mul (h : Test φ) (hg : ContDiff ℝ ∞ ψ) : Test (fun p => ψ p * φ p) :=
  ⟨hg.mul h.smooth, h.compact.mul_left⟩

theorem diff {V : Plane → ℝ} (h : Test V) (e : Plane) : Test (partialAt e V) :=
  ⟨partial_smooth h.smooth e,h.compact.fderiv_apply ℝ e⟩

theorem deriv_test {g : ℝ → ℝ} (h : Test g) : Test (deriv g) :=
  ⟨(contDiff_infty_iff_deriv.mp h.smooth).2,h.compact.deriv⟩

theorem integral_cont {V : Plane → ℝ} (h : Test V) {I : Set ℝ} {μ : ℝ → Law}
    (hc : lawContinuous I μ) : ContinuousOn (fun t => ∫ p, V p ∂(μ t).val) I := by
  obtain ⟨_,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h.compact h.smooth (by simp)
  exact hc.observable hL

theorem integrable {V : Plane → ℝ} (h : Test V) (μ : Law) : Integrable V μ.val := by
  let : IsProbabilityMeasure _ := μ.property.1
  exact h.cont.integrable_of_hasCompactSupport h.compact

end Test

end KineticCanards
