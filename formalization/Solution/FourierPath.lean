module
public import Solution.FourierSpace
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.Tactic.Ring

/-! The chain rule along time-dependent Fourier characteristics. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

open ContinuousLinearMap (toSpanSingleton toSpanSingletonLIE)

theorem chain {F A B : ℝ → ℝ → ℂ} (hA : ∀ t s, HasDerivAt (fun r => F r s) (A t s) t)
    (hB : ∀ t s, HasDerivAt (fun r => F t r) (B t s) s)
    (cA : Continuous ↿A) (cB : Continuous ↿B) {τ : ℝ → ℝ} {s d : ℝ}
    (hd : HasDerivAt τ d s) :
    HasDerivAt (fun r => F (τ r) r) (↑d*A (τ s) s + B (τ s) s) s := by
  have hf := hasStrictFDerivAt_uncurry_coprod (f := F)
    (f₁ := fun t u => toSpanSingleton ℝ (A t u))
    (f₂ := fun t u => toSpanSingleton ℝ (B t u))
    (u := (τ s,s))
    (Eventually.of_forall fun z => (hA z.1 z.2).hasFDerivAt)
    (Eventually.of_forall fun z => (hB z.1 z.2).hasFDerivAt)
    (((toSpanSingletonLIE ℝ ℂ).continuous.comp cA).continuousAt)
    (((toSpanSingletonLIE ℝ ℂ).continuous.comp cB).continuousAt)
  convert
    hf.hasFDerivAt.comp_hasDerivAt (f := fun x => (τ x,x)) s (hd.prodMk (hasDerivAt_id' s)) using 1
  · rfl
  change _ = d • A (τ s) s + (1:ℝ) • B (τ s) s
  simp [Complex.real_smul]

theorem along (H : MomentFlow K b a ε D μ) (h : Mode V) (k l : Plane)
    {τ : ℝ → ℝ} {s d : ℝ} (hd : HasDerivAt τ d s) :
    HasDerivAt (fun r => coeff μ V (τ r) (line k l r))
      (↑d*timeOp K b a ε D μ V (τ s) (line k l s) +
        I*coeff μ (fun p => V p*dot l p) (τ s) (line k l s)) s := by
  refine chain (F := fun t r => coeff μ V t (line k l r))
    (A := fun t r => timeOp K b a ε D μ V t (line k l r))
    (B := fun t r => I*coeff μ (fun p => V p*dot l p) t (line k l r))
    (fun t r => time_deriv H h t _) (fun t => freq_deriv H h t k l) ?_ ?_ hd
  · have hx : Continuous (fun z : ℝ × ℝ => x (μ z.1)) :=
      (H.continuous (Mode.coord 0)).comp continuous_fst
    have h0 : Continuous (fun z : ℝ × ℝ => line k l z.2 0) := by unfold line; fun_prop
    have h1 : Continuous (fun z : ℝ × ℝ => line k l z.2 1) := by unfold line; fun_prop
    have hV := coeff_joint H h k l
    have hD := coeff_joint H h.dv k l
    have hF := coeff_joint H (h.op K b a ε D 0) k l
    have hG := coeff_joint H ((Mode.voltage K 0).mul h) k l
    have hR := coeff_joint H ((Mode.recovery b a ε).mul h) k l
    have hm := Complex.continuous_ofReal.comp ((continuous_const (y := K)).mul hx)
    have hξ := Complex.continuous_ofReal.comp h0
    have hη := Complex.continuous_ofReal.comp h1
    exact ((hF.add (hm.mul hD)).sub
      ((continuous_const.mul (hξ.pow 2)).mul hV)).add (continuous_const.mul
        ((hξ.mul ((hG.add (hm.mul hV)).add (continuous_const.mul hD))).add (hη.mul hR)))
  · exact continuous_const.mul (coeff_joint H (h.mul (dot_mode l)) k l)

end KineticCanards.Transform
