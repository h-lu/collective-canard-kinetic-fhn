module
public import Solution.Realization
public import Solution.VoltageTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The additive driver is fixed at the right endpoint while differentiating
the absolutely continuous part of a trajectory. This avoids a stochastic
integral of the cubic drift.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KineticCanards

theorem fderiv_point (V : Plane → ℝ) (p : Plane) (v w : ℝ) :
    fderiv ℝ V p (point v w) = v * dV V p + w * dW V p := by
  have he : point v w = v • point 1 0 + w • point 0 1 := by
    ext i
    fin_cases i <;> simp
  rw [he,map_add,map_smul,map_smul]
  rfl

@[simp] theorem shift_shift (k l : ℝ) (p : Plane) : shift k (shift l p) = shift (l+k) p := by
  ext i
  fin_cases i <;> simp [shift,add_assoc]

@[fun_prop] theorem shift_pair : Continuous (fun z : ℝ × Plane => shift z.1 z.2) :=
  Driven.shift_cont continuous_snd continuous_fst

namespace Driven
open Wiener
def first (K b a ε m : ℝ) (V : Plane → ℝ) (p : Plane) (k : ℝ) :=
  Gibbs.force K m (p 1) (p 0) * dV V (shift k p) +
  ε*(p 0 + a - b*p 1)*dW V (shift k p)

theorem first_zero (K b a ε m : ℝ) (V : Plane → ℝ) (p : Plane) :
    first K b a ε m V p 0 = spatial K b a ε 0 m V p := by
  simp only [first,spatial,f,Gibbs.force,shift_zero]
  ring

theorem first_cont {Z : Type*} [TopologicalSpace Z] {m k : Z → ℝ} {p : Z → Plane}
    {V : Plane → ℝ} (hv : Test V) (K b a ε : ℝ)
    (hm : Continuous m) (hp : Continuous p) (hk : Continuous k) :
    Continuous (fun z => first K b a ε (m z) V (p z) (k z)) := by
  have hd : Continuous (dV V) := (hv.diff _).cont
  have hw : Continuous (dW V) := (hv.diff _).cont
  have ht := shift_cont hp hk
  unfold first Gibbs.force
  exact (Continuous.mul (by fun_prop) (hd.comp ht)).add (Continuous.mul (by fun_prop) (hw.comp ht))

variable {K b ε : ℝ} (h : Range K b ε) (a : ℝ) (m g : Signal) (p : Plane) {V : Plane → ℝ}

theorem fixed_deriv (hv : Test V) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r => V (shift (g t) (path h a m p g r)))
      (first K b a ε (m s) V (state h a m p g s) (g t - g s)) (Ioi s) s := by
  have hd := ((solves h a m p g).right hs).mono Ioi_subset_Ici_self
  have hs' : HasDerivWithinAt (fun r => shift (g t) (path h a m p g r))
      (vector K b a ε m g s (path h a m p g s)) (Ioi s) s := by
    simp only [shift_add]
    exact hd.add_const _
  have he := (hv.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt s hs'
  unfold first state
  rw [shift_shift,add_sub_cancel]
  unfold vector drift at he
  rw [fderiv_point] at he
  exact he

theorem path_integral (hv : Test V) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    V (state h a m p g t) - V (shift (g t - g s) (state h a m p g s)) =
      ∫ r in s..t, first K b a ε (m r) V (state h a m p g r) (g t - g r) := by
  have hc := first_cont hv K b a ε m.continuous (state_continuous h a m p g)
    (continuous_const (y := g t) |>.sub g.continuous)
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hst
    (hv.cont.comp ((shift_continuous (g t)).comp (path_continuous h a m p g))).continuousOn
    (fun r hr => fixed_deriv h a m g p hv t (hs.trans hr.1.le)) (hc.intervalIntegrable _ _)
  unfold state
  rw [shift_shift,add_sub_cancel]
  exact he.symm

end Driven
end KineticCanards
