module
public import Solution.CircuitIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Control of a small displacement through a smooth function, with a varying base point. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Circuit
open Variance Speed Passage Passage.Stage Response
open EvenDescent (right right_smooth right_deriv)


variable {K b Rm L A ρ s t : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {j : Stage} {n : ℕ}


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E × ℝ → ℝ} {x y : ι → E} {u v f g : ι → ℝ}

def increment (F : E × ℝ → ℝ) (p : E × ℝ) :=
  ∫ t in Ioc (0:ℝ) 1, fderiv ℝ F (p.1,t*p.2) (0,1)

theorem increment_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (increment F) := by
  let J (p : E × ℝ) (t : ℝ) := fderiv ℝ F (p.1,t*p.2) (0,1)
  have hd : ContDiff ℝ ∞ (fun p => fderiv ℝ F p (0,1)) :=
    (h.fderiv_right (by simp)).clm_apply contDiff_const
  have hs : ContDiff ℝ ∞ (Function.uncurry J) :=
    hd.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))
  exact ContDiff.parametric_integral (f := J) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne hs

theorem increment_eq (h : ContDiff ℝ ∞ F) (e : E) (z : ℝ) :
    z*increment F (e,z) = F (e,z)-F (e,0) := by
  let J (y : ℝ) := fderiv ℝ F (e,y) (0,1)
  have hg : ContDiff ℝ ∞ (fun p => fderiv ℝ F p (0,1)) :=
    (h.fderiv_right (by simp)).clm_apply contDiff_const
  have hd : Continuous J := hg.continuous.comp (continuous_const.prodMk continuous_id)
  have he (s : ℝ) : HasDerivAt (fun s => F (e,s)) (J s) s :=
    (h.differentiable (by simp) (e,s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s e).prodMk (hasDerivAt_id' s))
  unfold increment
  rw [← intervalIntegral.integral_of_le zero_le_one]
  change z*(∫ t in (0:ℝ)..1, J (t*z)) = _
  rw [intervalIntegral.mul_integral_comp_mul_right,one_mul,zero_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
    (hd.intervalIntegrable _ _)

variable [ProperSpace E]

theorem increment_zero (hf : ContDiff ℝ ∞ F) (h : Twin l d x y (fun _ => 1))
    (ht : Twin l d u v w) (hw : w =O[l] fun _ => (1:ℝ)) :
    Twin l d (fun i => F (x i,u i)-F (x i,0)) (fun i => F (y i,v i)-F (y i,0)) w :=
  (ht.mul_bdd ((h.pair (ht.trans hw)).smooth (increment_smooth hf))).congr
    (Eventually.of_forall fun _ => increment_eq hf _ _) (Eventually.of_forall fun _ => increment_eq hf _ _)

theorem increment_at (hf : ContDiff ℝ ∞ F) (h : Twin l d x y (fun _ => 1))
    (hs : Twin l d f g (fun _ => 1)) (ht : Twin l d (fun i => u i-f i) (fun i => v i-g i) w)
    (hw : w =O[l] fun _ => (1:ℝ)) :
    Twin l d (fun i => F (x i,u i)-F (x i,f i)) (fun i => F (y i,v i)-F (y i,g i)) w := by
  have hc : ContDiff ℝ ∞ (fun p : (E × ℝ) × ℝ => F (p.1.1,p.1.2+p.2)) := by fun_prop
  simpa only [add_zero,add_sub_cancel] using increment_zero hc (h.pair hs) ht hw
end KineticCanards.Circuit
