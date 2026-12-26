module
public import Solution.Rapid
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-! A joint smoothness criterion in the three real variables. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

abbrev Domain := ℝ × ℝ × ℝ

open ContinuousLinearMap (toSpanSingleton toSpanSingletonLIE)

theorem coprod_smooth {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    {f : Domain → E →L[ℝ] ℂ} {g : Domain → G →L[ℝ] ℂ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun z => (f z).coprod (g z)) :=
  (hf.clm_comp (contDiff_const (c := ContinuousLinearMap.fst ℝ E G))).add
    (hg.clm_comp (contDiff_const (c := ContinuousLinearMap.snd ℝ E G)))

theorem smooth_succ {F A B C : Domain → ℂ} {n : ℕ}
    (ha : ContDiff ℝ n A) (hb : ContDiff ℝ n B) (hc : ContDiff ℝ n C)
    (da : ∀ z : Domain, HasDerivAt (fun t => F (t,z.2)) (A z) z.1)
    (db : ∀ z : Domain, HasDerivAt (fun v => F (z.1,v,z.2.2)) (B z) z.2.1)
    (dc : ∀ z : Domain, HasDerivAt (fun w => F (z.1,z.2.1,w)) (C z) z.2.2) :
    ContDiff ℝ ((n : ℕ∞ω) + 1) F := by
  let T := toSpanSingletonLIE ℝ ℂ
  let X := fun z => (T (B z)).coprod (T (C z))
  let Y := fun z => (T (A z)).coprod (X z)
  have ht : ContDiff ℝ n T := T.toContinuousLinearEquiv.contDiff
  have hx : ContDiff ℝ n X := coprod_smooth (ht.comp hb) (ht.comp hc)
  have hy : ContDiff ℝ n Y := coprod_smooth (ht.comp ha) hx
  have dh (t : ℝ) (p : ℝ × ℝ) : HasFDerivAt (fun r => F (t,r)) (X (t,p)) p := by
    exact (hasStrictFDerivAt_uncurry_coprod (f := fun v w => F (t,v,w))
      (f₁ := fun v w => T (B (t,v,w))) (f₂ := fun v w => T (C (t,v,w))) (u := p)
      (Eventually.of_forall fun v => (db (t,v)).hasFDerivAt)
      (Eventually.of_forall fun v => (dc (t,v)).hasFDerivAt)
      (((ht.comp hb).continuous.comp (continuous_const.prodMk continuous_id)).continuousAt)
      (((ht.comp hc).continuous.comp (continuous_const.prodMk continuous_id)).continuousAt)).hasFDerivAt
  have d (z : Domain) : HasFDerivAt F (Y z) z := by
    exact (hasStrictFDerivAt_uncurry_coprod (f := fun t p => F (t,p))
      (f₁ := fun t p => T (A (t,p))) (f₂ := fun t p => X (t,p)) (u := z)
      (Eventually.of_forall fun v => (da v).hasFDerivAt)
      (Eventually.of_forall fun v => dh v.1 v.2)
      ((ht.comp ha).continuous.continuousAt) hx.continuous.continuousAt).hasFDerivAt
  rw [contDiff_succ_iff_fderiv]
  exact ⟨fun z => (d z).differentiableAt,by simp,by
    rw [show fderiv ℝ F = Y from funext fun z => (d z).fderiv]
    exact hy⟩

end KineticCanards.Transform
