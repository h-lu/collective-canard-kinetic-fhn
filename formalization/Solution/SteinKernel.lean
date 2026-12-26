module
public import Solution.FibreDynamics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A Poisson equation for the fast scalar generator. The normalized Stein
kernel and its primitive are estimated in physical coordinates. None of
the bounds divide by the diffusivity.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace KineticCanards.Gibbs

theorem lower_integral_nonneg {f : ℝ → ℝ} (hi : Integrable f)
    (h : ∫ t, f t = 0) (v : ℝ)
    (hs : (∀ t ≤ v, 0 ≤ f t) ∨ (∀ t ≥ v, f t ≤ 0)) :
    0 ≤ ∫ t in Iic v, f t := by
  rcases hs with hl | hr
  · exact setIntegral_nonneg measurableSet_Iic hl
  · have ht : (∫ t in (Iic v)ᶜ, f t) ≤ 0 := by
      rw [compl_Iic]
      exact integral_nonpos_of_ae ((ae_restrict_mem measurableSet_Ioi).mono
        (fun t ht => hr _ (mem_Ioi.mp ht).le))
    linarith [integral_add_compl (measurableSet_Iic (a := v)) hi]

def massGap (K D m w v : ℝ) := ∫ t in Iic v, (m-t)*weight K D m w t

/-- This kernel is scaled by K so its expectation measures feedback. -/
def U (K D m w v : ℝ) := K * massGap K D m w v / (D * weight K D m w v)

variable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (m w : ℝ)
include hK hd

theorem gap_integrable :
    Integrable (fun t => (m-t)*weight K D m w t) := by
  simp_rw [sub_mul]
  exact ((weight_integrable hK hd m w).const_mul _).sub (by
    simpa using weight_moment hK hd m w 1)

theorem gap_zero (hw : w = Tilt.graph K D m) :
    (∫ t, (m-t)*weight K D m w t) = 0 := by
  obtain ⟨h₀,h₁,_,he⟩ := (Tilt.consistency hK hd m w).mp hw
  simp_rw [sub_mul]
  rw [integral_sub (h₀.const_mul _) h₁, integral_const_mul,he,sub_self]

theorem massGap_nonneg (hw : w = Tilt.graph K D m) (v : ℝ) :
    0 ≤ massGap K D m w v := by
  apply lower_integral_nonneg (gap_integrable hK hd _ _) (gap_zero hK hd m w hw)
  rcases le_total v m with h | h
  · exact Or.inl fun t ht => mul_nonneg (sub_nonneg.mpr (ht.trans h)) (weight_pos _ _ _ _ _).le
  · exact Or.inr fun t ht => mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (h.trans ht)) (weight_pos _ _ _ _ _).le

theorem force_integrable :
    Integrable (fun v => force K m w v * weight K D m w v) := by
  have h₁ : Integrable (fun v => v * weight K D m w v) := by
    simpa using weight_moment hK hd m w 1
  simp_rw [force,sub_mul (K*m-w-(K-1)*_),sub_mul (K*m-w),mul_assoc (K-1),div_mul_eq_mul_div]
  exact (((weight_integrable hK hd m w).const_mul _).sub
    (h₁.const_mul _)).sub ((weight_moment hK hd m w 3).div_const _)

omit hK in
theorem weighted_deriv (v : ℝ) :
    HasDerivAt (fun t => D*weight K D m w t) (force K m w v * weight K D m w v) v := by
  convert! (weight_deriv K D m w v).const_mul D using 1
  field_simp

theorem force_integral (v : ℝ) :
    (∫ t in Iic v, force K m w t * weight K D m w t) = D * weight K D m w v := by
  have hi := (force_integrable hK hd m w).integrableOn (s := Iic v)
  have hh := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (fun t _ => weighted_deriv hd m w t) hi ((weight_integrable hK hd m w).const_mul D).integrableOn
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => weighted_deriv hd m w t) hi hh,sub_zero]

theorem massGap_le (hw : w = Tilt.graph K D m) (v : ℝ) :
    (K-1 + v^2/4)*massGap K D m w v ≤ D * weight K D m w v := by
  let c := K-1 + v^2/4
  let g := fun t => force K m w t - c * (m-t)
  have hi := force_integrable hK hd m w
  have hj := (gap_integrable hK hd m w).const_mul c
  have h₀ := integral_eq_zero_of_hasDerivAt_of_integrable (weighted_deriv hd m w)
    hi ((weight_integrable hK hd m w).const_mul D)
  have he (t : ℝ) : g t - g v = (friction K t v - c) * (v-t) := by
    unfold g friction force
    ring
  have hf (t : ℝ) : 0 ≤ friction K t v - c := by
    unfold friction c
    nlinarith [sq_nonneg (2*t+v)]
  rw [← force_integral hK hd m w v, massGap, ← sub_nonneg, ← integral_const_mul,
    ← integral_sub hi.integrableOn hj.integrableOn]
  apply lower_integral_nonneg (hi.sub hj)
  · simp only [Pi.sub_apply]
    rw [integral_sub hi hj,integral_const_mul,h₀,gap_zero hK hd m w hw,mul_zero,sub_zero]
  · simp only [Pi.sub_apply, ← mul_assoc, ← sub_mul]
    rcases le_total 0 (g v) with h | h
    · left
      intro t ht
      apply mul_nonneg _ (weight_pos _ _ _ _ _).le
      exact h.trans (sub_nonneg.mp ((he t).symm ▸ mul_nonneg (hf t) (sub_nonneg.mpr ht)))
    · right
      intro t ht
      apply mul_nonpos_of_nonpos_of_nonneg _ (weight_pos _ _ _ _ _).le
      apply le_trans (b := g v) _ h
      apply sub_nonpos.mp
      rw [he]
      exact mul_nonpos_of_nonneg_of_nonpos (hf t) (sub_nonpos.mpr ht)

end KineticCanards.Gibbs
