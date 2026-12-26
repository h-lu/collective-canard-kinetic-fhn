module
public import Solution.MaskedGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniformity over a class of smooth tests at a fixed left endpoint.
Both constants may depend on that endpoint and the cutoff radius. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Dual

theorem main_jet (n : ℕ) (K b a ε D m : ℝ) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ {B V}, Jet 3 B V → Jet 1 (L * B) (mainOp n K b a ε D m V) := by
  have hx := (window_test n).mul (ψ := voltageDrift K m) (by unfold voltageDrift f; fun_prop)
  have hy := (window_test n).mul (recovery_smooth b a ε)
  have hz := (window_test n).mul (ψ := fun _ => D) contDiff_const
  obtain ⟨X,hX⟩ := jet_of_test 1 hx
  obtain ⟨Y,hY⟩ := jet_of_test 1 hy
  obtain ⟨Z,hZ⟩ := jet_of_test 1 hz
  have h₁ := hX.nonneg
  have h₂ := hY.nonneg
  have h₃ := hZ.nonneg
  refine ⟨2*(X+Y+Z),by positivity,?_⟩
  intro B V hv
  have hd := (hv.diff axisV).lower
  have hw := (hv.diff axisW).lower
  have hj := (hv.diff axisV).diff axisV
  have hh := ((hX.mul hd).add (hY.mul hw)).add (hZ.mul hj)
  convert! hh using 1
  · ring
  ext p
  unfold mainOp spatial dV dW voltageDrift recoveryDrift
  ring

def Frozen (n : ℕ) (K b a ε D m L : ℝ) :=
  ∀ {B V}, Jet 3 B V → Jet 1 (L * B) (mainOp n K b a ε D m V)

theorem field_bound (n : ℕ) (K b a ε m : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p, window n p ≠ 0 → |field n K m p| + |recoveryDrift b a ε p| ≤ R := by
  have hc := ((field_smooth n K m).continuous.abs.add (recovery_smooth b a ε).continuous.abs)
  obtain ⟨R,hR⟩ := (window_test n).compact.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max R 0,le_max_right _ _,fun p hp => ?_⟩
  exact (le_abs_self _).trans ((hR p (subset_tsupport _ hp)).trans (le_max_left _ _))

theorem expected_step (n : ℕ) (K b a ε m : ℝ) {D h R B : ℝ}
    (hD : 0 ≤ D) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hr : ∀ p, window n p ≠ 0 → |field n K m p| + |recoveryDrift b a ε p| ≤ R)
    {V : Plane → ℝ} (hv : Jet 3 B V) (q : Law) :
    |(∫ p, mask n (step (field n K m) (recoveryDrift b a ε) D h V) p ∂q.val) -
      (∫ p, mask n V p ∂q.val) - h * (∫ p, mainOp n K b a ε D m V p ∂q.val)| ≤
    B * remainder D R h * h := by
  have hc (k : ℝ) : ContDiff ℝ ∞ (advance (field n K m) (recoveryDrift b a ε) h k) := by
    have hF := field_smooth n K m
    have hG := recovery_smooth b a ε
    unfold advance
    fun_prop
  have hs : ContDiff ℝ ∞ (step (field n K m) (recoveryDrift b a ε) D h V) :=
    contDiff_const.mul ((hv.smooth.comp (hc _)).add (hv.smooth.comp (hc _)))
  have hi := (mask_test n hs).integrable q
  have hj := (mask_test n hv.smooth).integrable q
  have hk := (main_test n K b a ε D m hv.smooth).integrable q
  rw [← integral_const_mul,← integral_sub hi hj]
  erw [← integral_sub (hi.sub hj) (hk.const_mul h)]
  apply integral_bound
  intro p
  simp only [Pi.sub_apply,mask,mainOp]
  rw [← mul_assoc h,← sub_mul,← sub_mul,abs_mul]
  by_cases hp : window n p = 0
  · rw [hp,abs_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hv.nonneg (remainder_nonneg hD hR hh)) hh
  apply (mul_le_of_le_one_right (abs_nonneg _) (window_le _ _)).trans
  have he := step_error hv hh hD p (hr p hp)
  rw [field_eq hp] at he
  exact he

theorem frozen_variation {n : ℕ} {K b a ε D m L : ℝ} (hf : Frozen n K b a ε D m L)
    {B : ℝ} {V : Plane → ℝ} (hv : Jet 3 B V) (μ ν : Law) :
    |(∫ p, mainOp n K b a ε D m V p ∂μ.val) -
      (∫ p, mainOp n K b a ε D m V p ∂ν.val)| ≤ B * (2*L * W₂ μ ν) := by
  have hh := observable_bound (hf hv).lip μ ν
  refine hh.trans (le_of_eq ?_)
  change 2*(L*B)*W₂ μ ν = _
  ring

end KineticCanards.Dual
