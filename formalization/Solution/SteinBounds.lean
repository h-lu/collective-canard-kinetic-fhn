module
public import Solution.SteinMaximum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology ContDiff NNReal
namespace KineticCanards.Gibbs

theorem gradient_le {K D m w C : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hK : 128 ≤ K) (hd : 0 < D) (hh : ∀ t, |g t| ≤ 2)
    (he : ∀ v, D * deriv g v + force K m w v * g v = C * (m-v))
    (x : ℝ) : deriv g x ≤ 1 := by
  by_contra! h
  obtain ⟨v,hv,hv',hv''⟩ := gradient_max hg hh x h
  have ht := stein_twice hg K D m w C he v
  rw [hv',mul_zero,add_zero] at ht
  have hv₁ := mul_lt_mul_of_pos_left hv (show 0 < K-1+v^2 by nlinarith [sq_nonneg v])
  have hv₂ : -v*g v ≤ 2*|v| := by
    rw [mul_comm 2,neg_mul]
    exact (neg_le_abs _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hh v) (abs_nonneg _)))
  linarith [mul_nonpos_of_nonneg_of_nonpos hd.le hv'',
    show 2*|v| ≤ 1+v^2 by nlinarith [sq_nonneg (|v|-1),sq_abs v]]

variable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (m w : ℝ) (hw : w = Tilt.graph K D m)
include hK hd hw

theorem U_deriv_bound (v : ℝ) : |deriv (U K D m w) v| ≤ 1 := by
  have hh (t : ℝ) : |U K D m w t| ≤ 2 := (U_bound hK hd m w hw t).trans (by norm_num)
  have hg := U_smooth hK hd m w
  refine abs_le.mpr ⟨?_, gradient_le hg hK hd hh (stein hK hd m w) v⟩
  have hu : ∀ t, D * deriv (-U K D m w) t + force K m w t * (-U K D m w) t =
      -K * (m-t) := by
    intro t
    simp
    linarith [stein hK hd m w t]
  have ht := gradient_le hg.neg hK hd (by simpa using hh) hu v
  simp at ht
  linarith

theorem U_lipschitz : LipschitzWith 1 (U K D m w) := by
  apply lipschitzWith_of_nnNorm_deriv_le ((U_smooth hK hd m w).differentiable (by simp))
  intro t
  rw [← NNReal.coe_le_coe,coe_nnNorm,Real.norm_eq_abs,NNReal.coe_one]
  exact U_deriv_bound hK hd _ _ hw t

theorem U_sub (v v' : ℝ) : |U K D m w v' - U K D m w v| ≤ |v'-v| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using
    (U_lipschitz hK hd m w hw).dist_le_mul v' v

theorem Φ_mono : Monotone (Φ K D m w) := by
  apply monotone_of_deriv_nonneg (fun v => (Φ_deriv hK hd m w v).differentiableAt)
  rw [deriv_Φ hK hd]
  exact U_nonneg hK hd m w hw

theorem Φ_bound (v : ℝ) : |Φ K D m w v| ≤ 2*K*π := by
  let H := fun v => 4*K*arctan v - Φ K D m w v
  have h (t : ℝ) :
      HasDerivAt H (4*K*(1/(1+t^2)) - U K D m w t) t :=
    ((hasDerivAt_arctan t).const_mul _).sub (Φ_deriv hK hd m w t)
  have hh : Monotone H := by
    apply monotone_of_deriv_nonneg (fun t => (h t).differentiableAt)
    intro t
    rw [(h t).deriv,sub_nonneg,← mul_div_assoc,mul_one]
    exact U_tail hK hd m w hw t
  have h₀ : Φ K D m w 0 = 0 := by simp [Φ]
  have hk : 0 < K := by linarith
  have hp := mul_pos hk Real.pi_pos
  have hm := Φ_mono hK hd m w hw
  rcases le_total 0 v with hv | hv
  · have hi := hh hv
    simp only [H,h₀,arctan_zero,mul_zero,sub_zero] at hi
    rw [abs_of_nonneg (h₀.symm.trans_le (hm hv))]
    linarith [mul_lt_mul_of_pos_left (arctan_lt_pi_div_two v) hk]
  · have hi := hh hv
    simp only [H,h₀,arctan_zero,mul_zero,sub_zero] at hi
    rw [abs_of_nonpos ((hm hv).trans_eq h₀)]
    linarith [mul_lt_mul_of_pos_left (neg_pi_div_two_lt_arctan v) hk]

end KineticCanards.Gibbs
