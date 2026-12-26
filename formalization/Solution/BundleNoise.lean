module
public import Solution.BundleDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The symmetric two-point noise step and its uniform remainder. -/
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


def noiseStep (d : ℝ) (f : ℝ → ℝ) (x : ℝ) := (f (x+d)+f (x+-d))/2
def third (d : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  (f (u+d)-f u-d*deriv f u-d^2/2*deriv (deriv f) u)/d^3

theorem third_smooth (hf : ContDiff ℝ ∞ f) (h : ℝ) : ContDiff ℝ ∞ (third h f) := by
  have hg := (contDiff_infty_iff_deriv.mp hf).2
  have hh := (contDiff_infty_iff_deriv.mp hg).2
  unfold third
  fun_prop

theorem third_deriv (hf : ContDiff ℝ ∞ f) (h : ℝ) : deriv (third h f) = third h (deriv f) := by
  funext u
  have hg := (contDiff_infty_iff_deriv.mp hf).2
  have hh := (contDiff_infty_iff_deriv.mp hg).2
  have hd := ((hf.differentiable (by simp) _).hasDerivAt.comp u ((hasDerivAt_id' u).add_const h))
  refine (((((hd.sub (hf.differentiable (by simp) u).hasDerivAt).sub
    ((hg.differentiable (by simp) u).hasDerivAt.const_mul h)).sub
    ((hh.differentiable (by simp) u).hasDerivAt.const_mul (h^2/2))).div_const (h^3)).congr_deriv ?_).deriv
  simp only [mul_one,third]

theorem Bundle.third (hf : Bundle φ) (hd : ∃ B, ∀ i, |d i| ≤ B)
    (hp : ∀ i, d i ≠ 0) : Bundle (fun i => Tests.third (d i) (φ i)) := by
  apply of_through (fun i => third_smooth (hf.smooth i) _)
  intro n
  have base (φ : ι → ℝ → ℝ) (hf : Bundle φ) : Poly (fun i => Tests.third (d i) (φ i)) := by
    obtain ⟨a,ha,hA⟩ := hf.slope.slope.slope.poly.around (Poly.scalar hd)
    apply ha.mono
    intro i u
    have hi := hp i
    rw [Tests.third,abs_div,abs_pow,div_le_iff₀ (by positivity),abs_of_nonneg (hA i u).1]
    exact scalar_three (hf.smooth i) (hA i u).1 (hA i u).2
  induction n generalizing φ with
  | zero => exact Through.zero.mpr (base _ hf)
  | succ n ih =>
    refine Through.succ.mpr ⟨base _ hf,?_⟩
    simp only [fun i => third_deriv (hf.smooth i) (d i)]
    exact ih hf.slope

theorem noise_smooth (hf : ContDiff ℝ ∞ f) (v : ℝ) : ContDiff ℝ ∞ (noiseStep v f) := by
  unfold noiseStep; fun_prop

theorem noise_deriv (hf : ContDiff ℝ ∞ f) (v : ℝ) : deriv (noiseStep v f) = noiseStep v (deriv f) := by
  have hd (x d : ℝ) := ((hf.differentiable (by simp) _).hasDerivAt.comp x ((hasDerivAt_id' x).add_const d))
  funext x
  exact (((((hd x v).add (hd x (-v))).div_const 2)).congr_deriv (by simp [noiseStep])).deriv

theorem noise_jet (hf : ContDiff ℝ ∞ f) (v : ℝ) (n : ℕ) :
    jet n (noiseStep v f) = noiseStep v (jet n f) := by
  induction n with
  | zero => simp [jet]
  | succ n ih =>
    simp only [jet,iteratedDeriv_succ] at ih ⊢
    rw [ih,noise_deriv (jet_smooth hf n)]

theorem noise_identity (f : ℝ → ℝ) (hd : h ≠ 0) (x : ℝ) :
    noiseStep h f x = f x + h^2/2*deriv (deriv f) x +
      h^3*((third h f x-third (-h) f x)/2) := by
  unfold noiseStep third
  field_simp
  ring

end Tests
end KineticCanards.Response
