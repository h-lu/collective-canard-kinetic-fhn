module
public import Solution.ReturnChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Smooth derivative after division by amplitude, including amplitude zero. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

namespace Data
variable (H : Data)

theorem at_zero (σ : ℝ) : H.T (σ,0) = H.Q (σ,0) := by
  simp [T,H.zero,W,J,N,anti]

theorem flat (σ : ℝ) : right H.T (σ,0) = 0 := by
  have hw := (H.wd σ (-(0:ℝ))).comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  have hn := ((H.basis σ).flux (-(0:ℝ))).comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  have hh := (right_deriv H.ts σ 0).unique ((hw.mul (H.m_deriv σ)).sub hn)
  simp only [along,Function.comp_apply,neg_zero,H.zero] at hh
  rw [hh]
  unfold W
  ring

theorem t_deriv (σ s : ℝ) : HasDerivAt (along H.T σ) (s*H.slope (σ,s)) s := by
  rw [slope,divided_eq (right_smooth H.ts),H.flat,sub_zero]
  exact right_deriv H.ts σ s

def coeff (p : ℝ × ℝ) := H.W p*H.W (p.1,-p.2)*(H.h p+H.h (p.1,-p.2))

theorem coeff_pos (σ s : ℝ) : 0 < H.coeff (σ,s) :=
  mul_pos (mul_pos (exp_pos _) (exp_pos _)) (add_pos (H.pos _) (H.pos _))

theorem coeff_smooth : ContDiff ℝ ∞ H.coeff :=
  (H.ws.mul (mirror_smooth H.ws)).mul (H.smooth.add (mirror_smooth H.smooth))

theorem slope_eq (σ : ℝ) (hs : 0 < s) :
    (s * H.slope (σ,s)) * (s * evenSum H.W (σ,s)) =
      H.coeff (σ,s) * (localMean (along H.h σ) (along H.Q σ) s -
        endpoint (along H.J σ) (along H.N σ) s) := by
  have he : 0 < den (along H.J σ) s :=
    sub_pos.mpr (H.weight_mono σ (show -s < s by linarith))
  have hd := (H.basis σ).crossing_deriv (H.pos (σ,s)) (H.pos (σ,-s)) he
  have hf : along H.T σ =ᶠ[𝓝 s] crossing (along H.J σ) (along H.N σ) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    change H.W (σ,-t) * H.M (σ,t) - H.N (σ,-t) = _
    rw [H.m_eq σ (show 0 < t from ht).ne']
    rfl
  rw [evenSum_eq H.ws]
  exact (eq_div_iff he.ne').mp ((H.t_deriv σ s).unique (hd.congr_of_eventuallyEq hf))

theorem slope_bound (hK : 128 ≤ K) (hb : 49/100 < b ∧ b < 1/2)
    (hs : 0 < s) (hc : ∀ t ∈ Ioc 0 s, Cubic K b (along H.h 0) (along H.Q 0) t) :
    H.slope (0,s)*evenSum H.W (0,s) ≤ -H.coeff (0,s)/100 := by
  have hx := (H.basis 0).separation hK hb hs hc
  have he := H.slope_eq 0 hs
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hs)).mp
  linarith only [he,mul_le_mul_of_nonneg_left hx (H.coeff_pos 0 s).le]

theorem strict (hK : 128 ≤ K) (hb : 49/100 < b ∧ b < 1/2)
    (hA : 0 < A) (hc : ∀ t ∈ Ioc 0 A, Cubic K b (along H.h 0) (along H.Q 0) t)
    (hs : s ∈ Icc (0:ℝ) A) : H.slope (0,s) < 0 := by
  have hh : ∀ t ∈ Ioc 0 A, H.slope (0,t)*evenSum H.W (0,t) ≤ -H.coeff (0,t)/100 :=
    fun t ht => H.slope_bound hK hb ht.1 (fun r hr => hc r (Ioc_subset_Ioc_right ht.2 hr))
  have h₁ := ((along_smooth H.ss 0).continuous.mul
    (along_smooth (evenSum_smooth H.ws) 0).continuous)
  have h₂ := ((along_smooth H.coeff_smooth 0).continuous.neg.div_const 100)
  have h₃ := le_on_closure hh h₁.continuousOn h₂.continuousOn
    (show s ∈ closure (Ioc 0 A) by rwa [closure_Ioc hA.ne])
  by_contra! hn
  linarith [mul_nonneg hn (H.den_pos 0 s).le,H.coeff_pos 0 s]

theorem strict_near (hK : 128 ≤ K) (hb : 49/100 < b ∧ b < 1/2)
    (hA : 0 < A) (hc : ∀ t ∈ Ioc 0 A, Cubic K b (along H.h 0) (along H.Q 0) t) :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ s ∈ Icc (0:ℝ) A, H.slope (σ,s) < 0 :=
  uniform_lt isCompact_Icc H.ss.continuous continuous_const fun _ hs => H.strict hK hb hA hc hs

end Data
end KineticCanards.Variance
