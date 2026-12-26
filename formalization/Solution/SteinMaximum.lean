module
public import Solution.SteinEquation
public import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A maximum principle on the whole line, with no assumptions on the
derivatives at infinity. Small slopes on either side suffice. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace KineticCanards.Gibbs

theorem max_second {f : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt f x)
    (hx : IsLocalMax f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! h
  have hm := isLocalMin_of_deriv_deriv_pos h hx.deriv_eq_zero hc
  have hh : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [show ∀ᶠ y in 𝓝 x, f y ≤ f x from hx,
      show ∀ᶠ y in 𝓝 x, f x ≤ f y from hm] with y hy hz
    exact le_antisymm hy hz
  exact h.ne' (by simpa using hh.deriv.deriv_eq)

theorem small_slope {f : ℝ → ℝ} (hc : Differentiable ℝ f)
    (hh : ∀ t, |f t| ≤ 2) (x : ℝ) :
    ∃ y ∈ Ioo x (x+4), deriv f y ≤ 1 := by
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope f (show x < x+4 by linarith)
    hc.continuous.continuousOn hc.differentiableOn
  refine ⟨y,hy,?_⟩
  rw [he,div_le_iff₀ (by linarith : 0 < x+4-x)]
  linarith [(abs_le.mp (hh x)).1,(abs_le.mp (hh (x+4))).2]

theorem gradient_max {f : ℝ → ℝ} (hc : ContDiff ℝ ∞ f)
    (hh : ∀ t, |f t| ≤ 2) (x : ℝ) (hx : 1 < deriv f x) :
    ∃ y, 1 < deriv f y ∧ deriv (deriv f) y = 0 ∧ deriv (deriv (deriv f)) y ≤ 0 := by
  obtain ⟨hf,hd⟩ := contDiff_infty_iff_deriv.mp hc
  obtain ⟨l,hl,hl'⟩ := small_slope hf hh (x-4)
  obtain ⟨r,hr,hr'⟩ := small_slope hf hh x
  have hx' : x ∈ Icc l r := ⟨by linarith [hl.2],hr.1.le⟩
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx'⟩ hd.continuous.continuousOn
  have hg := hx.trans_le (hm hx')
  have hly : l < y := lt_of_le_of_ne hy.1 (by rintro rfl; linarith)
  have hyr : y < r := lt_of_le_of_ne hy.2 (by rintro rfl; linarith)
  have hw := hm.isLocalMax (Icc_mem_nhds hly hyr)
  exact ⟨y,hg,hw.deriv_eq_zero,max_second hd.continuous.continuousAt hw⟩

theorem force_deriv (K m w x : ℝ) : HasDerivAt (force K m w) (-(K-1+x^2)) x := by
  have hh := hasDerivAt_id' x
  convert! ((hh.const_mul (K-1)).const_sub (K*m-w)).sub ((hh.pow 3).div_const 3) using 1
  ring

theorem stein_twice {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (K D m w C : ℝ) (he : ∀ v, D * deriv g v + force K m w v * g v = C * (m-v))
    (v : ℝ) : D * deriv (deriv (deriv g)) v + force K m w v * deriv (deriv g) v =
      2*v*g v + 2*(K-1+v^2)*deriv g v := by
  obtain ⟨hg₀,hg'⟩ := contDiff_infty_iff_deriv.mp hg
  obtain ⟨hg₁,hg''⟩ := contDiff_infty_iff_deriv.mp hg'
  have hg₂ := (contDiff_infty_iff_deriv.mp hg'').1
  have ha (x : ℝ) :
      D * deriv (deriv g) x + (-(K-1+x^2)*g x + force K m w x * deriv g x) = -C := by
    have h := ((hg₁ x).hasDerivAt.const_mul D).add ((force_deriv K m w x).mul (hg₀ x).hasDerivAt)
    have h' : HasDerivAt (fun t => C * (m-t)) _ x :=
      ((hasDerivAt_id' x).const_sub m).const_mul C
    change HasDerivAt (fun t => D * deriv g t + force K m w t * g t) _ x at h
    simp_rw [he] at h
    simpa using h.unique h'
  have hn := ((((hasDerivAt_id' v).pow 2).const_add (K-1)).neg).mul (hg₀ v).hasDerivAt
  have hh := ((hg₂ v).hasDerivAt.const_mul D).add
    (hn.add ((force_deriv K m w v).mul (hg₁ v).hasDerivAt))
  change HasDerivAt (fun t => D * deriv (deriv g) t +
    (-(K-1+t^2)*g t + force K m w t * deriv g t)) _ v at hh
  simp_rw [ha] at hh
  have hi := hh.unique (hasDerivAt_const v (-C))
  norm_num at hi
  linarith

end KineticCanards.Gibbs
