module
public import Solution.CenteredPast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform estimates in all fixed moment orders, allowing weights to vanish. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open scoped ENNReal
variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable {μ : ProbabilityMeasure E} {ν : ι → ProbabilityMeasure E} {f g : E → ℝ} {B : ℝ}

variable {Y : ι → ProbabilityMeasure E} {X Z : ι → E → ℝ} {d e a w : ι → ℝ}


theorem Full.cauchy (H : Full μ) (hf : Moderate f) (hg : Moderate g) :
    mean μ (fun p => f p*g p)^2 ≤
      mean μ (fun p => f p^2)*mean μ (fun p => g p^2) := by
  let A := mean μ (fun p => f p^2)
  let C := mean μ (fun p => f p*g p)
  let D := mean μ (fun p => g p^2)
  have hx (a b : ℝ) : 0 ≤ a^2*A+2*a*b*C+b^2*D := by
    have hi := ((Moderate.const (a^2)).mul (hf.pow 2))
    have hj := ((Moderate.const (2*a*b)).mul (hf.mul hg))
    have hk := ((Moderate.const (b^2)).mul (hg.pow 2))
    have h : 0 ≤ mean μ (fun p => a^2*f p^2+2*a*b*(f p*g p)+b^2*g p^2) :=
      integral_nonneg fun p => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (a*f p+b*g p)]
    rw [H.add (hi.add hj) hk,H.add hi hj,mean_mul,mean_mul,mean_mul] at h
    exact h
  change C^2 ≤ A*D
  rcases (show 0 ≤ D from integral_nonneg fun _ => sq_nonneg _).eq_or_lt with he|he
  · rw [← he,mul_zero]
    by_contra! h
    have hm := hx 1 (-(1+A)/(2*C))
    have hc : C ≠ 0 := by exact ne_of_apply_ne (fun x => x^2) (by simpa using h.ne')
    rw [← he,mul_zero,add_zero] at hm
    have hg : 2*1*(-(1+A)/(2*C))*C = -(1+A) := by field_simp
    linarith
  apply le_of_mul_le_mul_right _ he
  linarith [hx D (-C)]

theorem Full.square (H : Full μ) (hf : Moderate f) : mean μ f^2 ≤ mean μ (fun p => f p^2) := by
  simpa using H.cauchy hf (Moderate.const 1)

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem mean_nonneg (μ : ProbabilityMeasure E) (f : E → ℝ) (hf : ∀ p, 0 ≤ f p) : 0 ≤ mean μ f :=
  integral_nonneg hf

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem mean_rpow_nonneg (μ : ProbabilityMeasure E) (f : E → ℝ) (n : ℕ) :
    0 ≤ mean μ (fun p => |f p|^n) := mean_nonneg _ _ fun _ => by positivity

omit [NormedAddCommGroup E] [BorelSpace E] in
theorem mean_sq_nonneg (μ : ProbabilityMeasure E) (f : E → ℝ) :
    0 ≤ mean μ (fun p => f p^2) := integral_nonneg fun _ => sq_nonneg _

theorem order_of_square {x y : ι → ℝ} (h : (fun i => x i^2) =O[l] fun i => y i^2) :
    x =O[l] y := by
  obtain ⟨C,hc,hh⟩ := h.positive_bound (Eventually.of_forall fun _ => sq_nonneg _)
  refine isBigO_iff.mpr ⟨√C,?_⟩
  filter_upwards [hh] with i hi
  rw [abs_of_nonneg (sq_nonneg _)] at hi
  simpa only [Real.norm_eq_abs,sqrt_sq_eq_abs,sqrt_mul hc.le] using sqrt_le_sqrt hi

structure Scale (l : Filter ι) (Y : ι → ProbabilityMeasure E) (X : ι → E → ℝ) (w : ι → ℝ) : Prop where
  full : ∀ᶠ i in l, Full (Y i)
  regular : ∀ᶠ i in l, Moderate (X i)
  order : ∀ n : ℕ, (fun i => mean (Y i) (fun p => |X i p|^n)) =O[l] fun i => w i^n

namespace Scale
variable (H : Scale l Y X w)
include H

omit [BorelSpace E] in
theorem comp {p : κ → ι} (hp : Tendsto p k l) : Scale k (fun j => Y (p j)) (fun j => X (p j))
    (fun j => w (p j)) :=
  ⟨hp.eventually H.full,hp.eventually H.regular,fun n => (H.order n).comp_tendsto hp⟩

omit [BorelSpace E] in
theorem trans (hw : w =O[l] e) : Scale l Y X e :=
  ⟨H.full,H.regular,fun n => (H.order n).trans (hw.pow n)⟩

theorem avg : (fun i => mean (Y i) (X i)) =O[l] w := by
  apply order_of_square
  have hh := H.order 2
  simp only [sq_abs] at hh
  refine IsBigO.trans ?_ hh
  refine IsBigO.by_pos ?_
  filter_upwards [H.full,H.regular] with i hf hg
  exact ⟨sq_nonneg _,hf.square hg⟩

omit [BorelSpace E] in
theorem abs : Scale l Y (fun i p => |X i p|) w :=
  ⟨H.full,H.regular.mono fun _ hi => hi.abs,fun n => by simpa only [abs_abs] using H.order n⟩

omit [BorelSpace E] in
theorem neg : Scale l Y (fun i p => -X i p) w :=
  ⟨H.full,H.regular.mono fun _ hi => hi.neg,fun n => by simpa only [abs_neg] using H.order n⟩

omit [BorelSpace E] in
theorem congr {Z : ι → E → ℝ} (h : ∀ᶠ i in l, ∀ p, X i p = Z i p) : Scale l Y Z w := by
  have he := h.mono fun i hi => funext hi
  exact ⟨H.full,(H.regular.and he).mono fun _ hi => hi.2 ▸ hi.1,
    fun n => (H.order n).congr' (he.mono fun i hi => by simp only [hi]) .rfl⟩

theorem mono (hg : ∀ᶠ i in l, Moderate (Z i))
    (hh : ∀ᶠ i in l, ∀ p, |Z i p| ≤ |X i p|) : Scale l Y Z w := by
  refine ⟨H.full,hg,fun n => IsBigO.trans (IsBigO.by_pos ?_) (H.order n)⟩
  filter_upwards [H.full,H.regular,hg,hh] with i hμ hu hv hi
  exact ⟨mean_rpow_nonneg ..,hμ.mono (hv.abs.pow n) (hu.abs.pow n)
    (fun p => pow_le_pow_left₀ (abs_nonneg _) (hi p) _)⟩

omit H [BorelSpace E] in
theorem scalar (hy : ∀ᶠ i in l, Full (Y i)) (hd : d =O[l] w) :
    Scale l Y (fun i _ => d i) w := by
  refine ⟨hy,Eventually.of_forall fun _ => Moderate.const _,fun n => ?_⟩
  simpa only [mean_const,Real.norm_eq_abs] using hd.norm_left.pow n

end Scale
end KineticCanards.Response
