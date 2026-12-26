module
public import Solution.ScalarTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Divided differences with a variable polynomial displacement at all derivative orders. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

namespace Tests
variable {f g a : ℝ → ℝ} {n m : ℕ} {B C : ℝ}
variable {φ ψ ξ : ι → ℝ → ℝ} {d e : ι → ℝ}


def move (h : ℝ) (g : ℝ → ℝ) (u : ℝ) := u+h*g u
def slope (h : ℝ) (g f : ℝ → ℝ) (u : ℝ) := (f (move h g u)-f u)/h
def second (h : ℝ) (g f : ℝ → ℝ) (u : ℝ) := (slope h g f u-g u*deriv f u)/h

lemma slope_deriv (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : h ≠ 0) (u : ℝ) :
    deriv (slope h g f) u = slope h g (deriv f) u + deriv g u*deriv f (move h g u) := by
  have hm : HasDerivAt (move h g) (1+h*deriv g u) u :=
    (hasDerivAt_id' u).add (((contDiff_infty_iff_deriv.mp hg).1 u).hasDerivAt.const_mul _)
  have hv := (contDiff_infty_iff_deriv.mp hf).1
  refine (((((hv _).hasDerivAt.comp u hm).sub (hv u).hasDerivAt).div_const h).congr_deriv ?_).deriv
  unfold slope
  field_simp
  ring

lemma second_deriv (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : h ≠ 0) (u : ℝ) :
    deriv (second h g f) u = second h g (deriv f) u + deriv g u*slope h g (deriv f) u := by
  have ht := (contDiff_infty_iff_deriv.mp hf).2
  have hx : ContDiff ℝ ∞ (slope h g f) :=
    ((hf.comp (contDiff_id.add (contDiff_const.mul hg))).sub hf).div_const _
  have hd := ((hx.differentiable (by simp) u).hasDerivAt.sub
    (((contDiff_infty_iff_deriv.mp hg).1 u).hasDerivAt.mul ((contDiff_infty_iff_deriv.mp ht).1 u).hasDerivAt))
  refine ((hd.div_const h).congr_deriv ?_).deriv
  rw [slope_deriv hf hg hh]
  unfold second slope
  ring

namespace Bundle

theorem moved (hg : Bundle ψ) (hd : ∃ B, ∀ i, |d i| ≤ B) :
    Bundle (fun i => move (d i) (ψ i)) := coord.add ((scalar hd).mul hg)

theorem first_diff (hf : Bundle φ) (hg : Bundle ψ) (hd : ∃ B, ∀ i, |d i| ≤ B)
    (hp : ∀ i, d i ≠ 0) : Bundle (fun i => Tests.slope (d i) (ψ i) (φ i)) := by
  have hi := hg.moved hd
  have hs (φ : ι → ℝ → ℝ) (hf : Bundle φ) (i : ι) :
      ContDiff ℝ ∞ (Tests.slope (d i) (ψ i) (φ i)) :=
    (((hf.smooth i).comp (hi.smooth i)).sub (hf.smooth i)).div_const _
  apply of_through (hs φ hf)
  intro n
  have base (φ : ι → ℝ → ℝ) (hf : Bundle φ) :
      Poly (fun i => Tests.slope (d i) (ψ i) (φ i)) := by
    obtain ⟨a,ha,hA⟩ := hf.slope.poly.around ((Poly.scalar hd).mul hg.poly)
    apply (ha.mul hg.poly).mono
    intro i u
    rw [Tests.slope,abs_div,abs_mul,abs_of_nonneg (hA i u).1,div_le_iff₀ (abs_pos.mpr (hp i))]
    have he := scalar_one ((contDiff_infty_iff_deriv.mp (hf.smooth i)).1) (hA i u).2
    rw [abs_mul,mul_comm |d i|,← mul_assoc] at he
    exact he
  induction n generalizing φ with
  | zero => exact Through.zero.mpr (base _ hf)
  | succ n ih =>
    refine Through.succ.mpr ⟨base _ hf,?_⟩
    simp only [show ∀ i, deriv (Tests.slope (d i) (ψ i) (φ i)) =
      (fun u => Tests.slope (d i) (ψ i) (deriv (φ i)) u +
        deriv (ψ i) u*deriv (φ i) (move (d i) (ψ i) u)) from
        fun i => funext (slope_deriv (hf.smooth i) (hg.smooth i) (hp i))]
    have hu := hg.slope.mul (hf.slope.comp hi)
    exact (ih hf.slope).add (hu.through _) (hs _ hf.slope) hu.smooth

theorem second_diff (hf : Bundle φ) (hg : Bundle ψ) (hd : ∃ B, ∀ i, |d i| ≤ B)
    (hp : ∀ i, d i ≠ 0) : Bundle (fun i => second (d i) (ψ i) (φ i)) := by
  have hs (φ : ι → ℝ → ℝ) (hf : Bundle φ) (i : ι) :
      ContDiff ℝ ∞ (second (d i) (ψ i) (φ i)) :=
    (((hf.first_diff hg hd hp).smooth i).sub ((hg.mul hf.slope).smooth i)).div_const _
  apply of_through (hs φ hf)
  intro n
  have base (φ : ι → ℝ → ℝ) (hf : Bundle φ) :
      Poly (fun i => second (d i) (ψ i) (φ i)) := by
    obtain ⟨a,ha,hA⟩ := hf.slope.slope.poly.around ((Poly.scalar hd).mul hg.poly)
    apply (ha.mul (hg.poly.pow 2)).mono
    intro i u
    have hi := hp i
    have he := scalar_two (hf.smooth i) (hA i u).1 (hA i u).2
    rw [abs_mul,mul_pow] at he
    unfold second Tests.slope move
    rw [show ((φ i (u+d i*ψ i u)-φ i u)/d i-ψ i u*deriv (φ i) u)/d i =
      (φ i (u+d i*ψ i u)-φ i u-d i*ψ i u*deriv (φ i) u)/d i^2 by field_simp,
      abs_div,abs_mul,abs_of_nonneg (hA i u).1,abs_pow,abs_pow,
      div_le_iff₀ (by positivity),mul_assoc (a i u),mul_comm (|ψ i u|^2)]
    exact he
  induction n generalizing φ with
  | zero => exact Through.zero.mpr (base _ hf)
  | succ n ih =>
    refine Through.succ.mpr ⟨base _ hf,?_⟩
    simp only [show ∀ i, deriv (second (d i) (ψ i) (φ i)) =
      (fun u => second (d i) (ψ i) (deriv (φ i)) u +
        deriv (ψ i) u*Tests.slope (d i) (ψ i) (deriv (φ i)) u) from
        fun i => funext (second_deriv (hf.smooth i) (hg.smooth i) (hp i))]
    have hu := hg.slope.mul (hf.slope.first_diff hg hd hp)
    exact (ih hf.slope).add (hu.through _) (hs _ hf.slope) hu.smooth

end Bundle
end Tests
end KineticCanards.Response
