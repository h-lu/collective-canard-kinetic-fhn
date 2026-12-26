module

public import Solution.GibbsBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A closed differentiation rule for all unnormalized tilt moments. Only
one differentiation under the integral is needed per order of moment.
Higher smoothness follows by induction simultaneously for all orders.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Tilt

def termGradient (K : ℝ) (n : ℕ) (z : Param) (u : ℝ) : Param →L[ℝ] ℝ :=
  ∑ i : Fin 4, term K (n + (i.val + 1)) z u • fderiv ℝ (coeff K i) z

def gradient (K : ℝ) (n : ℕ) (z : Param) : Param →L[ℝ] ℝ :=
  ∑ i : Fin 4, moment K (n + (i.val + 1)) z • fderiv ℝ (coeff K i) z

theorem term_deriv (K : ℝ) (n : ℕ) (z : Param) (u : ℝ) :
    HasFDerivAt (fun p => term K n p u) (termGradient K n z u) z := by
  have hd : HasFDerivAt (fun p => logDensity K p u)
      (∑ i : Fin 4, u ^ (i.val + 1) • fderiv ℝ (coeff K i) z) z := by
    exact HasFDerivAt.fun_sum (A := fun i p => u ^ (i.val + 1) * coeff K i p)
      (fun i _ => (((coeff_smooth K i).differentiable (by simp) z).hasFDerivAt).const_mul _)
  convert! hd.exp.const_mul (u ^ n) using 1
  unfold termGradient term density
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul, pow_add]
  congr 1
  ring

theorem gradient_integral {K : ℝ} (hK : 128 ≤ K) (n : ℕ) (z : Param) :
    (∫ u, termGradient K n z u) = gradient K n z := by
  unfold termGradient gradient
  rw [integral_finsetSum _ (fun i _ => (integrable_term hK _ z).smul_const _)]
  simp_rw [integral_smul_const]
  rfl

def majorGradient (K : ℝ) (n : ℕ) (z : Param) (u : ℝ) :=
  ∑ i : Fin 4, majorant (n + (i.val + 1)) (z.2 ^ 2 + 1) u * (‖fderiv ℝ (coeff K i) z‖ + 1)

theorem integrable_majorGradient (K : ℝ) (n : ℕ) (z : Param) :
    Integrable (majorGradient K n z) :=
  integrable_finsetSum _ (fun _ _ => (integrable_majorant _ _).mul_const _)

theorem local_domination {K : ℝ} (hK : 128 ≤ K) (n : ℕ) (z : Param) :
    ∀ᶠ p in 𝓝 z, ∀ u, ‖termGradient K n p u‖ ≤ majorGradient K n z u := by
  have h₁ : ∀ᶠ p : Param in 𝓝 z, p.2 ^ 2 < z.2 ^ 2 + 1 :=
    ((continuous_snd.pow 2).tendsto z).eventually (gt_mem_nhds (by simp))
  have h₂ : ∀ᶠ p : Param in 𝓝 z, ∀ i : Fin 4,
      ‖fderiv ℝ (coeff K i) p‖ < ‖fderiv ℝ (coeff K i) z‖ + 1 := by
    apply eventually_all.mpr
    intro i
    have hc := (coeff_smooth K i).continuous_fderiv (by simp)
    exact (hc.norm.tendsto z).eventually (gt_mem_nhds (by simp))
  filter_upwards [h₁, h₂] with p hp hd
  intro u
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul (term_le hK _ hp.le u) (hd i).le (norm_nonneg _)
    ((norm_nonneg _).trans (term_le hK _ hp.le u))

theorem moment_deriv {K : ℝ} (hK : 128 ≤ K) (n : ℕ) (z : Param) :
    HasFDerivAt (moment K n) (gradient K n z) z := by
  have hs := local_domination hK n z
  rw [← gradient_integral hK]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := term K n)
    (F' := termGradient K n) (s := {p | ∀ u, ‖termGradient K n p u‖ ≤ majorGradient K n z u})
    hs (Eventually.of_forall fun p => (continuous_term K n p).aestronglyMeasurable)
    (integrable_term hK n z) ?_ ?_ (integrable_majorGradient K n z) ?_
  · have h : Continuous (termGradient K n z) :=
      continuous_finsetSum _ (fun _ _ => (continuous_term K _ z).smul continuous_const)
    exact h.aestronglyMeasurable
  · exact ae_of_all _ fun u _ hp => hp u
  · exact ae_of_all _ fun u p _ => term_deriv K n p u

theorem moment_smooth {K : ℝ} (hK : 128 ≤ K) (n : ℕ) : ContDiff ℝ ∞ (moment K n) := by
  rw [contDiff_infty]
  intro m
  induction m generalizing n with
  | zero =>
    exact contDiff_zero.mpr (Differentiable.continuous (𝕜 := ℝ)
      (fun z => (moment_deriv hK n z).differentiableAt))
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨gradient K n, ?_, moment_deriv hK n⟩
    unfold gradient
    exact ContDiff.sum fun i _ =>
      (ih _).smul ((coeff_smooth K i).fderiv_right (by simp))

end KineticCanards.Tilt
