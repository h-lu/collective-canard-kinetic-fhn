module
public import Solution.PlanarCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! First and second derivatives of the reciprocal stiffness at the fold. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

variable {z R Rm : ℝ}
namespace Physical
variable (P : Physical K b R)

theorem a_zero : P.a (0,0) = 2 ∧ right P.a (0,0) = -1 := by
  have hh : ∀ᶠ z in 𝓝 (0:ℝ), P.jv (0,z) = 2*z-z^2 := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ) < 0)
      (show 0 < R by linarith [P.radius.1])] with z hz
    exact P.j_eq P.strong P.radius.1 hz
  have ht := hasDerivAt_id' (0:ℝ)
  have he := (ht.mul (right_deriv P.a_smooth 0 0)).unique
    (((ht.const_mul 2).sub (ht.pow 2)).congr_of_eventuallyEq
      (show (fun z : ℝ => z)*(along P.a 0) =ᶠ[𝓝 (0:ℝ)] _ from by
        filter_upwards [hh] with z hz
        exact (P.factor_tangent _ _).symm.trans hz))
  have h₀ : P.a (0,0) = 2 := by simpa using he
  have hf : along P.a 0 =ᶠ[𝓝 (0:ℝ)] fun z => 2-z := by
    filter_upwards [hh] with z hz
    by_cases h : z = 0
    · simp [along,h,h₀]
    apply mul_left_cancel₀ h
    exact (P.factor_tangent _ _).symm.trans (hz.trans (by ring))
  exact ⟨h₀,(right_deriv P.a_smooth 0 0).unique ((ht.const_sub 2).congr_of_eventuallyEq hf)⟩

theorem planar_zero : P.planar 0 = Branch.center b := by
  rw [planar,flow,P.B_jet,(P.at_fold 0).2,P.a_zero.1,P.a_zero.2,Branch.center]
  ring

theorem stiff_germ (σ : ℝ) :
    ∀ᶠ z in 𝓝 (0:ℝ), P.G (σ,z)*(K-z*P.a (σ,z)) = 1 := by
  have h : 2*1 < K-P.jv (σ,0) := by rw [P.factor_tangent,zero_mul]; linarith [P.strong]
  have hc := (along_smooth (contDiff_const.sub P.js) σ).continuous.tendsto 0 (f :=
    along (fun p => K-P.jv p) σ)
  filter_upwards [hc.eventually (lt_mem_nhds h)] with z hz
  rw [Chart.G,clip_eq zero_lt_one (show 2*1 ≤ K-P.jv (σ,z) from hz.le),← P.factor_tangent]
  exact one_div_mul_cancel (by change 2*1 < K-P.jv (σ,z) at hz; linarith)

theorem g_zero (σ : ℝ) : P.G (σ,0) = 1/K := by
  have h := (P.stiff_germ σ).self_of_nhds
  rw [zero_mul,sub_zero] at h
  exact (eq_div_iff (by linarith [P.strong] : K ≠ 0)).mpr h

theorem stiff_first (σ : ℝ) :
    ∀ᶠ z in 𝓝 (0:ℝ), right P.G (σ,z)*(K-z*P.a (σ,z)) +
      P.G (σ,z)*(-(P.a (σ,z)+z*right P.a (σ,z))) = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr (P.stiff_germ σ)] with z he
  have hd := (right_deriv P.g_smooth σ z).mul
    (((hasDerivAt_id' z).mul (right_deriv P.a_smooth σ z)).const_sub K)
  simpa only [Pi.mul_apply,one_mul] using hd.unique ((hasDerivAt_const z (1:ℝ)).congr_of_eventuallyEq he)

theorem g_first (σ : ℝ) : right P.G (σ,0) = P.a (σ,0)/K^2 := by
  have hh := (P.stiff_first σ).self_of_nhds
  have hk : 0 < K := by linarith [P.strong]
  simp only [zero_mul,sub_zero,add_zero,P.g_zero] at hh
  field_simp at hh ⊢
  linarith

theorem g_second (σ : ℝ) :
    right (right P.G) (σ,0) = 2*right P.a (σ,0)/K^2+2*P.a (σ,0)^2/K^3 := by
  have h₁ := right_deriv P.g_smooth σ 0
  have h₂ := right_deriv (right_smooth P.g_smooth) σ 0
  have h₃ := right_deriv P.a_smooth σ 0
  have h₄ := right_deriv (right_smooth P.a_smooth) σ 0
  have hi := hasDerivAt_id' (0:ℝ)
  have hd := (h₂.mul ((hi.mul h₃).const_sub K)).add (h₁.mul (h₃.add (hi.mul h₄)).neg)
  have he := hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (P.stiff_first σ))
  simp only [Pi.mul_apply,Pi.add_apply,Pi.neg_apply,zero_mul,one_mul,sub_zero,add_zero,
    P.g_zero,P.g_first] at he
  have hk : 0 < K := by linarith [P.strong]
  field_simp at he ⊢
  linarith

end Physical
end KineticCanards.Variance
