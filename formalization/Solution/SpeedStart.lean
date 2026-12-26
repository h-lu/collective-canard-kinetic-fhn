module
public import Solution.SpeedComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Removal of the square-root singularity by a quadratic change of independent variable. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

open Driven
scoped notation "seg" => (Icc (0:ℝ) 1)

def lift (f : ℝ → ℝ) (x : ℝ) := f (projIcc (0:ℝ) 1 zero_le_one x)

theorem lift_cont {f : ℝ → ℝ} (hf : ContinuousOn f seg) : Continuous (lift f) :=
  hf.domRestrict.comp continuous_projIcc

theorem lift_eq (f : ℝ → ℝ) (ht : t ∈ seg) : lift f t = f t := by
  simp [lift,projIcc_of_mem zero_le_one ht]

def integralPath (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, f s

theorem integral_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (integralPath f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem integral_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (integralPath f) :=
  continuous_iff_continuousAt.mpr fun t => (integral_deriv hf t).continuousAt

theorem start_lip {F : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry F))
    (hl : ∀ s ∈ seg, ∀ x y : ℝ, |F s x - F s y| ≤ c*|x-y|) (hc : 0 < c) :
    ∃ w : ℝ → ℝ, Continuous w ∧ w 0 = 0 ∧ ∀ s ∈ seg, HasDerivAt w (F s (w s)) s := by
  have hg (m : Signal) : Continuous (fun t => F t (m t)) :=
    hf.comp (continuous_id.prodMk m.continuous)
  let G : Signal → Signal := fun m =>
    ⟨integralPath (fun s => F s (m s)),integral_cont (hg m)⟩
  have hd (m : Signal) (t : ℝ) : HasDerivAt (G m) (F t (m t)) t := integral_deriv (hg m) t
  have hz (m : Signal) : G m 0 = 0 := by simp [G,integralPath]
  have H : Contractive (2*c) (fun m => ⟨lift (G m),lift_cont (G m).continuous.continuousOn⟩) := by
    intro m n t R ht hR hm
    let t' := (projIcc (0:ℝ) 1 zero_le_one t).val
    have ht' : t' ∈ seg := (projIcc _ _ zero_le_one t).property
    have hle : t' ≤ t := by simp [t',projIcc,ht]
    let B := fun z => R/2 * exp (2*c*z)
    have he : |G m t'-G n t'| ≤ B t' := by
      apply abs_compare ((G m).continuous.continuousOn.sub (G n).continuous.continuousOn)
        (show Continuous B by unfold B; fun_prop).continuousOn (a := 0) (b := t')
        (ht := right_mem_Icc.mpr ht'.1)
      · simp [B,hz]
        positivity
      intro z h i hi _
      refine ⟨_,_,(hd m z).sub (hd n z),((hasDerivAt_const_mul (2*c)).exp.const_mul (R/2)),?_⟩
      refine (le_abs_self _).trans ?_
      rw [abs_mul,hi,one_mul]
      have hh := hl z ⟨h.1.le,h.2.le.trans ht'.2⟩ (m z) (n z)
      exact (hh.trans (mul_le_mul_of_nonneg_left (hm z ⟨h.1.le,h.2.le.trans hle⟩)
        hc.le)).trans_eq (by ring)
    exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hle (by positivity))) (by positivity))
  obtain ⟨m,hm⟩ := H.finite zero_le_one
  refine ⟨G m,(G m).continuous,hz m,fun s hs => ?_⟩
  have he : lift (G m) s = m s := hm hs
  rw [lift_eq _ hs] at he
  rw [he]
  exact hd m s

def floorRoot (d t x : ℝ) := √(max x ((d*t)^2))

theorem root_lower (d t x : ℝ) : d*t ≤ floorRoot d t x :=
  (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.trans_le (sqrt_le_sqrt (le_max_right _ _)))

theorem root_lip (hd : 0 < d) (_ht : 0 ≤ t) (x y : ℝ) :
    t * |floorRoot d t x-floorRoot d t y| ≤ 1/d*|x-y| := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  have hu (z : ℝ) : floorRoot d t z ^ 2 = max z ((d*t)^2) :=
    sq_sqrt ((sq_nonneg _).trans (le_max_right _ _))
  have hh : d*t ≤ |floorRoot d t x+floorRoot d t y| :=
    ((root_lower d t x).trans (le_add_of_nonneg_right (sqrt_nonneg _))).trans (le_abs_self _)
  have he := mul_le_mul_of_nonneg_left hh (abs_nonneg (floorRoot d t x-floorRoot d t y))
  rw [← abs_mul,mul_comm (_-_) (_+_),← sq_sub_sq,hu,hu] at he
  linarith [abs_max_sub_max_le_abs x y ((d*t)^2)]

end KineticCanards.Speed
