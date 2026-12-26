module
public import Solution.CubicSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Rescaled primitives and smooth division by the signed height. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}


open EvenDescent (right right_deriv right_smooth)

scoped notation "Surface" => (ℝ × ℝ → ℝ)

def avg (F : Surface) (p : ℝ × ℝ) := ∫ t in Ioc (0:ℝ) 1, F (p.1,t*p.2)
def anti (F : Surface) (p : ℝ × ℝ) := ∫ t in (0:ℝ)..p.2, F (p.1,t)
def divided (F : Surface) := avg (right F)
def mirror (F : Surface) (p : ℝ × ℝ) := F (p.1,-p.2)
def evenSum (F : Surface) := divided F + mirror (divided F)
def along (F : Surface) (σ : ℝ) := fun t => F (σ,t)

variable {F : Surface}

theorem avg_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (avg F) := by
  let f (p : ℝ × ℝ) (t : ℝ) := F (p.1,t*p.2)
  have hs : ContDiff ℝ ∞ (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  exact ContDiff.parametric_integral (f := f) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne hs

theorem avg_zero (σ : ℝ) : avg F (σ,0) = F (σ,0) := by
  simp [avg,volume_real_Ioc]

theorem avg_eq (F : Surface) (σ s : ℝ) : s*avg F (σ,s) = anti F (σ,s) := by
  unfold avg anti
  dsimp
  rw [← intervalIntegral.integral_of_le zero_le_one]
  simpa using intervalIntegral.mul_integral_comp_mul_right
    (f := fun t => F (σ,t)) (a := 0) (b := 1) s

theorem anti_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (anti F) := by
  rw [show anti F = fun p : ℝ × ℝ => p.2*avg F p from funext fun p => (avg_eq F p.1 p.2).symm]
  exact contDiff_snd.mul (avg_smooth h)

theorem along_smooth (h : ContDiff ℝ ∞ F) (σ : ℝ) : ContDiff ℝ ∞ (along F σ) :=
  h.comp (contDiff_const.prodMk contDiff_id)

theorem anti_deriv (h : ContDiff ℝ ∞ F) (σ s : ℝ) :
    HasDerivAt (along (anti F) σ) (F (σ,s)) s := by
  have hc := (along_smooth h σ).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem divided_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (divided F) :=
  avg_smooth (right_smooth h)

theorem divided_zero (F : Surface) (σ : ℝ) : divided F (σ,0) = right F (σ,0) := avg_zero σ

theorem divided_eq (h : ContDiff ℝ ∞ F) (σ s : ℝ) :
    s * divided F (σ,s) = F (σ,s) - F (σ,0) := by
  have hc := (along_smooth (right_smooth h) σ).continuous
  unfold divided
  rw [avg_eq]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun t _ => right_deriv h σ t) (hc.intervalIntegrable _ _)

theorem mirror_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (mirror F) :=
  h.comp (contDiff_fst.prodMk contDiff_snd.neg)

theorem evenSum_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (evenSum F) :=
  (divided_smooth h).add (mirror_smooth (divided_smooth h))

theorem evenSum_zero (F : Surface) (σ : ℝ) : evenSum F (σ,0) = 2*right F (σ,0) := by
  simp [evenSum,mirror,divided_zero,two_mul]

theorem evenSum_eq (h : ContDiff ℝ ∞ F) (σ s : ℝ) :
    s * evenSum F (σ,s) = F (σ,s) - F (σ,-s) := by
  simp only [evenSum,Pi.add_apply,mirror]
  linarith [divided_eq h σ s,divided_eq h σ (-s)]

theorem evenSum_neg (F : Surface) (σ s : ℝ) : evenSum F (σ,-s) = evenSum F (σ,s) := by
  simp [evenSum,mirror,add_comm]

end KineticCanards.Variance
