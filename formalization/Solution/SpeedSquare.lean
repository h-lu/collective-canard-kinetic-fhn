module
public import Solution.SpeedStart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local regularization for speeds starting from zero. The lower barrier will remove the regularization. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {A B Y : ℝ → ℝ}

def root (d t x : ℝ) := √(max x (d^2*t))

structure Start (A B : ℝ → ℝ) (d : ℝ) (Y : ℝ → ℝ) : Prop where
  zero : Y 0 = 0
  deriv : ∀ t ∈ seg, HasDerivAt Y (A t + B t*root d t (Y t)) t

theorem root_sq (d x : ℝ) (ht : 0 ≤ t) : root d t x ^ 2 = max x (d^2*t) :=
  sq_sqrt ((mul_nonneg (sq_nonneg d) ht).trans (le_max_right _ _))

theorem root_pos (hd : 0 < d) (ht : 0 < t) (x : ℝ) : 0 < root d t x :=
  sqrt_pos.mpr ((mul_pos (sq_pos_of_pos hd) ht).trans_le (le_max_right _ _))

theorem root_exact (h : d^2*t ≤ x) : root d t x = √x := by rw [root,max_eq_left h]

theorem start (ha : ContinuousOn A seg) (hb : ContinuousOn B seg) (hd : 0 < d) :
    ∃ Y, Start A B d Y := by
  let f := lift A
  let g := lift B
  have hf : Continuous f := lift_cont ha
  have hg : Continuous g := lift_cont hb
  obtain ⟨C,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := seg))
  let F (s x : ℝ) := 2*s*(f (s^2)+g (s^2)*floorRoot d s x)
  have hF : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry floorRoot
    fun_prop
  have hl : ∀ s ∈ seg, ∀ x y : ℝ, |F s x - F s y| ≤ (2*(|C|+1)*(1/d))*|x-y| := by
    intro s hs x y
    have hs' : s^2 ∈ seg := ⟨sq_nonneg _,pow_le_one₀ hs.1 hs.2⟩
    have h₀ : |g (s^2)| ≤ |C|+1 := (hc _ hs').trans (by linarith [le_abs_self C])
    unfold F
    rw [← mul_sub,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg
      (mul_nonneg (by norm_num) hs.1),abs_mul]
    have hp := mul_le_mul h₀ (root_lip hd hs.1 x y) (mul_nonneg hs.1 (abs_nonneg _))
      (by positivity)
    linarith
  obtain ⟨w,hw,h₀,h₁⟩ := start_lip hF hl (by positivity)
  let G (t : ℝ) := f t + g t*root d t (w (√t))
  have hG : Continuous G := by unfold G root; fun_prop
  let Y := integralPath G
  have he : EqOn (fun s : ℝ => Y (s^2)) w seg := by
    have hy : Continuous Y := integral_cont hG
    refine same (by fun_prop) hw.continuousOn (by simp [Y,h₀,integralPath]) ?_
    intro s hs
    have hq : HasDerivAt (fun s : ℝ => s^2) (2*s) s := by
      convert (hasDerivAt_id' s).pow 2 using 1
      simp
    refine ⟨_,HasDerivAt.comp (h₂ := Y) (h := fun w => w^2) s (integral_deriv hG (s^2)) hq,?_⟩
    convert! h₁ s (Ioo_subset_Icc_self hs) using 1
    unfold G F floorRoot root
    simp only [sqrt_sq hs.1.le,mul_pow]
    ring
  refine ⟨Y,by simp [Y,integralPath],fun t ht => ?_⟩
  have h₂ := he (show √t ∈ seg from ⟨sqrt_nonneg _,sqrt_le_one.mpr ht.2⟩)
  dsimp only at h₂
  rw [sq_sqrt ht.1] at h₂
  convert! integral_deriv hG t using 1
  simp only [G,f,g,h₂,lift_eq _ ht]

theorem Start.cont (h : Start A B d Y) : ContinuousOn Y seg :=
  fun t ht => (h.deriv t ht).continuousAt.continuousWithinAt

end KineticCanards.Speed
