module
public import Solution.WaveGain
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A small calculus for integrable Fourier multipliers. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

theorem rapid_bound (H : MomentFlow K b a ε D μ) (h : Mode V)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hd : 0 < D) (n : ℕ) :
    ∃ C ≥ 0, ∀ t k, (1 + ‖k‖)^n * ‖coeff μ V t k‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := decay H h hb he hd (4*n)
  obtain ⟨A,hA,ha⟩ := coeff_bound H h
  refine ⟨2^n*max A C,by positivity,fun t k => ?_⟩
  rcases le_total ‖k‖ 1 with hk|hk
  · apply mul_le_mul _ ((ha t k).trans (le_max_left _ _)) (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hz : 0 < ‖k‖ := by linarith
  have heq : (√(√‖k‖))^4 = ‖k‖ := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have hh := hc t k (√(√‖k‖)) (by positivity) heq.le
  rw [pow_mul,heq] at hh
  apply (mul_le_mul_of_nonneg_left
    (hh.trans (le_max_right A C)) (show 0 ≤ (2:ℝ)^n by positivity)).trans'
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (norm_nonneg _)

abbrev Symbol := ℝ → Plane → ℂ

structure Rapid (F : Symbol) : Prop where
  time : ∀ k, Continuous (fun t => F t k)
  freq : ∀ t, Continuous (F t)
  estimate : ∀ n : ℕ, ∃ C ≥ 0, ∀ t k, (1+‖k‖)^n * ‖F t k‖ ≤ C

def coord (i : Fin 2) (F : Symbol) : Symbol := fun t k => (k i : ℂ)*F t k
def rescale (k : Plane) := (2*π) • k

theorem coeff_rapid (H : MomentFlow K b a ε D μ) (h : Mode V)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hd : 0 < D) : Rapid (coeff μ V) :=
  ⟨coeff_cont_time H h,coeff_cont_freq H h,rapid_bound H h hb he hd⟩

namespace Rapid
variable {F G : Symbol}

theorem add (hf : Rapid F) (hg : Rapid G) : Rapid (fun t k => F t k + G t k) := by
  refine ⟨fun k => (hf.time k).add (hg.time k),fun t => (hf.freq t).add (hg.freq t),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := hf.estimate n
  obtain ⟨B,hB,hb⟩ := hg.estimate n
  refine ⟨A+B,by positivity,fun t k => ?_⟩
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (show 0 ≤ (1+‖k‖)^n by positivity)).trans
  rw [mul_add]
  exact add_le_add (ha t k) (hb t k)

theorem smul {g : ℝ → ℂ} {R : ℝ} (hg : Continuous g) (hr : ∀ t, ‖g t‖ ≤ R) (hf : Rapid F) :
    Rapid (fun t k => g t * F t k) := by
  refine ⟨fun k => hg.mul (hf.time k),fun t => continuous_const.mul (hf.freq t),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := hf.estimate n
  have hR := (norm_nonneg _).trans (hr 0)
  refine ⟨R*A,by positivity,fun t k => ?_⟩
  rw [norm_mul,mul_left_comm]
  exact mul_le_mul (hr t) (ha t k) (by positivity) hR

theorem coordinate (i : Fin 2) (hf : Rapid F) : Rapid (coord i F) := by
  refine ⟨fun k => continuous_const.mul (hf.time k),
    fun t => Continuous.mul (by fun_prop) (hf.freq t),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := hf.estimate (n+1)
  refine ⟨A,hA,fun t k => ?_⟩
  apply (ha t k).trans'
  rw [coord,norm_mul,Complex.norm_real,← mul_assoc,pow_succ]
  gcongr
  exact (PiLp.norm_apply_le k i).trans (le_add_of_nonneg_left (by norm_num))

theorem majorant (hf : Rapid F) :
    ∃ g : Plane → ℝ, Integrable g ∧ ∀ t k, ‖F t (rescale k)‖ ≤ g k := by
  obtain ⟨C,hC,hc⟩ := hf.estimate 3
  have ht : Integrable (fun k : Plane => (1 + ‖k‖)^(-(3:ℝ))) :=
    integrable_one_add_norm (by norm_num [finrank_euclideanSpace_fin])
  let d := min 1 (2*π)
  have hp : 0 < d := by unfold d; positivity
  refine ⟨_,ht.const_mul (C/d^3),fun t k => ?_⟩
  have hle : d*(1+‖k‖) ≤ 1 + ‖rescale k‖ := by
    rw [rescale,norm_smul,Real.norm_of_nonneg (by positivity),mul_add,mul_one]
    exact add_le_add (min_le_left _ _)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have he := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 3)
    (norm_nonneg _)).trans (hc t (rescale k))
  rw [mul_pow] at he
  rw [rpow_neg (by positivity),rpow_ofNat,← div_eq_mul_inv]
  field_simp
  linarith

end Rapid
end KineticCanards.Transform
