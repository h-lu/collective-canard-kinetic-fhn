module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Smooth descent from signed noise to diffusivity on a closed half-plane.
For F even in σ we divide ∂σF by σ using an integral of ∂σσF. The result
is again smooth and even. This permits induction through every derivative,
including derivatives at the boundary.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace KineticCanards.EvenDescent

abbrev Pair := ℝ × ℝ

def EvenFirst (F : Pair → ℝ) : Prop := ∀ s x : ℝ, F (-s, x) = F (s,x)

def left (F : Pair → ℝ) (p : Pair) := fderiv ℝ F p (1,0)

def right (F : Pair → ℝ) (p : Pair) := fderiv ℝ F p (0,1)

variable {F : Pair → ℝ}

theorem left_smooth (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (left F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem right_smooth (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (right F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem left_deriv (hF : ContDiff ℝ ∞ F) (s x : ℝ) :
    HasDerivAt (fun r => F (r,x)) (left F (s,x)) s :=
  ((hF.differentiable (by simp) (s,x)).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

theorem right_deriv (hF : ContDiff ℝ ∞ F) (s x : ℝ) :
    HasDerivAt (fun y => F (s,y)) (right F (s,x)) x :=
  ((hF.differentiable (by simp) (s,x)).hasFDerivAt).comp_hasDerivAt x
    ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x))

theorem right_even (hF : ContDiff ℝ ∞ F) (he : EvenFirst F) : EvenFirst (right F) := by
  intro s x
  have h := right_deriv hF (-s) x
  simp_rw [he s] at h
  exact h.unique (right_deriv hF s x)

theorem left_odd (hF : ContDiff ℝ ∞ F) (he : EvenFirst F) (s x : ℝ) :
    left F (-s,x) = -left F (s,x) := by
  have hd : HasDerivAt (fun r : ℝ => F (-r,x)) (left F (-s,x) * (-1)) s :=
    (left_deriv hF (-s) x).comp s (hasDerivAt_neg s)
  have eq : (fun r : ℝ => F (-r,x)) = (fun r => F (r,x)) := funext fun r => he r x
  rw [eq] at hd
  linarith [hd.unique (left_deriv hF s x)]

/-- The quotient ∂σF/(2σ), with its smooth value at the origin. -/
def quotient (F : Pair → ℝ) (p : Pair) :=
  (∫ t in Ioc (0 : ℝ) 1, left (left F) (t * p.1,p.2)) / 2

theorem quotient_smooth (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (quotient F) := by
  have h := left_smooth (left_smooth hF)
  let g (p : Pair) (t : ℝ) := left (left F) (t * p.1,p.2)
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
    unfold Function.uncurry g
    fun_prop
  exact (ContDiff.parametric_integral (f := g) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne hg).div_const _

theorem quotient_mul (hF : ContDiff ℝ ∞ F) (he : EvenFirst F) (s x : ℝ) :
    quotient F (s,x) * (2 * s) = left F (s,x) := by
  have h0 : left F (0,x) = 0 := by
    have h := left_odd hF he 0 x
    rw [neg_zero] at h
    linarith
  have hg := left_smooth hF
  have hd (t : ℝ) : HasDerivAt (fun r => left F (r * s,x))
      (left (left F) (t * s,x) * s) t :=
    (left_deriv hg (t * s) x).comp (h₂ := fun r => left F (r,x)) t (hasDerivAt_mul_const s)
  have hc : Continuous (fun t => left (left F) (t * s,x) * s) := by
    have h := (left_smooth hg).continuous
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hd t) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_mul_const, one_mul,
    zero_mul, h0, sub_zero] at h
  unfold quotient
  dsimp only
  linarith

theorem quotient_even (hF : ContDiff ℝ ∞ F) (he : EvenFirst F) : EvenFirst (quotient F) := by
  intro s x
  by_cases hs : s = 0
  · simp [hs]
  apply mul_right_cancel₀ (show 2 * s ≠ 0 from mul_ne_zero two_ne_zero hs)
  have h := quotient_mul hF he (-s) x
  rw [left_odd hF he] at h
  linarith [quotient_mul hF he s x]

def lift (F : Pair → ℝ) (p : Pair) := F (Real.sqrt p.1, p.2)

def jac (F : Pair → ℝ) (p : Pair) : Pair →L[ℝ] ℝ :=
  lift (quotient F) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
    lift (right F) p • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem lift_continuous (hF : Continuous F) : Continuous (lift F) := by
  unfold lift
  fun_prop

theorem jac_continuous (hF : ContDiff ℝ ∞ F) : Continuous (jac F) :=
  ((lift_continuous (quotient_smooth hF).continuous).smul continuous_const).add
    ((lift_continuous (right_smooth hF).continuous).smul continuous_const)

theorem decompose (L : Pair →L[ℝ] ℝ) (a b : ℝ) : L (a,b) = a * L (1,0) + b * L (0,1) := by
  calc
    _ = L (a • ((1,0) : Pair) + b • ((0,1) : Pair)) := by simp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem lift_deriv_at (hF : ContDiff ℝ ∞ F) (he : EvenFirst F) {p : Pair} (hp : 0 < p.1) :
    HasFDerivAt (lift F) (jac F p) p := by
  have hs := (Real.sqrt_pos.mpr hp).ne'
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sqrt hp.ne'
  have h₂ := ((hF.differentiable (by simp) (Real.sqrt p.1,p.2)).hasFDerivAt).comp p
    (h₁.prodMk hasFDerivAt_snd)
  convert! h₂ using 1
  apply ContinuousLinearMap.ext
  rintro ⟨a,b⟩
  change quotient F (Real.sqrt p.1,p.2) * a + right F (Real.sqrt p.1,p.2) * b =
    fderiv ℝ F (Real.sqrt p.1,p.2) (1 / (2 * Real.sqrt p.1) * a, b)
  rw [decompose]
  change quotient F (Real.sqrt p.1,p.2) * a + right F (Real.sqrt p.1,p.2) * b =
    _ * left F (Real.sqrt p.1,p.2) + b * right F (Real.sqrt p.1,p.2)
  rw [← quotient_mul hF he]
  field_simp

abbrev half := Ici (0 : ℝ) ×ˢ (univ : Set ℝ)

theorem lift_deriv (hF : ContDiff ℝ ∞ F) (he : EvenFirst F) (p : Pair) :
    HasFDerivWithinAt (lift F) (jac F p) half p := by
  let U := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  have hcl : closure U = half := by simp [U, half, closure_prod_eq]
  rw [← hcl]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv (s := U) (f := lift F)
    (fun _ hy => (lift_deriv_at hF he hy.1).differentiableAt.differentiableWithinAt)
    ((convex_Ioi _).prod (convex_univ)) (isOpen_Ioi.prod isOpen_univ)
    (fun _ _ => (lift_continuous hF.continuous).continuousWithinAt)
  apply ((jac_continuous hF).continuousWithinAt (s := U) (x := p)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (lift_deriv_at hF he hy.1).fderiv.symm

theorem lift_smooth (hF : ContDiff ℝ ∞ F) (he : EvenFirst F) : ContDiffOn ℝ ∞ (lift F) half := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero => simpa using (lift_continuous hF.continuous).continuousOn (s := half)
  | succ n ih =>
    have hU : UniqueDiffOn ℝ half := (uniqueDiffOn_Ici _).prod uniqueDiffOn_univ
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU]
    refine ⟨by simp, jac F, ?_, fun p _ => lift_deriv hF he p⟩
    exact ((ih (quotient_smooth hF) (quotient_even hF he)).smul contDiffOn_const).add
      ((ih (right_smooth hF) (right_even hF he)).smul contDiffOn_const)

end KineticCanards.EvenDescent
