module
public import Solution.LinearHierarchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite sums of smooth coefficients times fixed polynomially bounded probes. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Tests
variable {X Y : ι → Slice} {φ ψ : ι → ℝ → ℝ} {f g : ℝ → ℝ}
variable {A B C : ι → Action} {d e w z : ι → ℝ}

variable {M N P Q : Zone ι → Action} {W : Zone ι → ℝ} {p : Zone ι}

variable {v₀ v₁ W₀ : Zone ι → ℝ} {R : ι → ℝ}

variable {v₂ a₀ a₁ W₁ W₂ : Zone ι → ℝ}


open Poisson
variable {F₀ G₀ : TestFn}

inductive SeparableTest : TestFn → Prop
  | term {a : Base → ℝ} {f : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hf : Nice f) :
      SeparableTest (fun p => a p.1*f p.2)
  | add {F G : TestFn} (h : SeparableTest F) (g : SeparableTest G) :
      SeparableTest (fun p => F p+G p)

namespace SeparableTest

theorem fixed (hf : Nice f) : SeparableTest (static f) := by
  simpa only [one_mul,static] using! term (a := fun _ => 1) contDiff_const hf

theorem regular (h : SeparableTest F₀) : Regular F₀ := by
  induction h with
  | term ha hf => exact (regular_param ha).mul hf.regular
  | add _ _ hu hv => exact hu.add hv

theorem test (h : SeparableTest F₀) (hf : Nice f) :
    SeparableTest (fun p => F₀ p*f p.2) := by
  induction h with
  | term ha hg => simp only [mul_assoc]; exact term ha (hg.mul hf)
  | add _ _ hu hv => simp only [add_mul]; exact hu.add hv

theorem cubic : SeparableTest Poisson.H := by
  have h := (term (a := fun p => -p.2) (by fun_prop) (Nice.coord.pow 2)).add
    (term (a := fun p => -(p.1/3)) (by fun_prop) (Nice.coord.pow 3))
  unfold Poisson.H
  simpa only [sub_eq_add_neg,neg_mul] using! h

theorem field (hK : 128 ≤ K) : SeparableTest (Poisson.A K) := by
  have h := (((term (Tilt.center_smooth hK) (Nice.const 1)).add
    (term (a := fun p => -(K-1+p.2^2)) (by fun_prop) Nice.coord)).add
    (term (a := fun p => -(p.1*p.2)) (by fun_prop) (Nice.coord.pow 2))).add
      (term (a := fun p => -(p.1^2/3)) (by fun_prop) (Nice.coord.pow 3))
  simpa only [Poisson.A,sub_eq_add_neg,neg_mul,mul_one] using! h

theorem shift_add (h : Regular F₀) (g : Regular G₀) :
    shiftDir (fun p => F₀ p+G₀ p) = fun p => shiftDir F₀ p+shiftDir G₀ p :=
  dir_add h.smooth g.smooth _

theorem shift_term {a : Base → ℝ} (ha : ContDiff ℝ ∞ a) (hf : Nice f) :
    shiftDir (fun p => a p.1*f p.2) = fun p =>
      deriv (fun x => a (p.1.1,x)) p.1.2*f p.2 := by
  ext ⟨⟨σ,x⟩,u⟩
  have hd : ContDiff ℝ ∞ (fun x => a (σ,x)) := ha.comp (contDiff_const.prodMk contDiff_id)
  exact (Poisson.shift_deriv (regular_param ha |>.mul hf.regular) σ x u).unique
    (((hd.differentiable (by simp)) x).hasDerivAt.mul_const (f u))

theorem shift_test (h : Regular F₀) (hf : Nice f) :
    shiftDir (fun p => F₀ p*f p.2) = fun p => shiftDir F₀ p*f p.2 := by
  ext ⟨⟨σ,x⟩,u⟩
  exact (Poisson.shift_deriv (h.mul hf.regular) σ x u).unique ((Poisson.shift_deriv h σ x u).mul_const (f u))

end SeparableTest

theorem Moving.scalar (H : Moving l X (stateX X) v₀)
    {a : Base → ℝ} (ha : ContDiff ℝ ∞ a) :
    Moving l X (fun p => a (env X p))
      (fun p => v₀ p*deriv (fun z => a (lift (sigma X) p,z)) (stateX X p)) := by
  filter_upwards [H] with y hy
  have hd : ContDiff ℝ ∞ (fun x => a (sigma X y,x)) := ha.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun i => congrArg (fun x => a (sigma X y,x)) (hy.1 i),fun i =>
    ⟨hd.continuous.comp_continuousOn (hy.2 i).cont,fun t ht => ?_⟩⟩
  exact (((hd.differentiable (by simp)) _).hasDerivAt.comp t
    ((hy.2 i).deriv t ht)).congr_deriv (by unfold series lift; dsimp; ring)
end KineticCanards.Response
