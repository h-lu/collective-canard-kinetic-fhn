module
public import Solution.LagSecond
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Linearity on fixed smooth tests and cancellation of the mass of the centered derivative. -/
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


namespace Tests.Acts
variable {Y Z : Action}

theorem plus (H : Acts Y) (G : Acts Z) : Acts (fun f => Y f+Z f) := by
  constructor
  · intro f g hf hg; rw [H.add hf hg,G.add hf hg]; ring
  intro r f hf; rw [H.cmul _ hf,G.cmul _ hf]; ring

theorem minus (H : Acts Y) (G : Acts Z) : Acts (fun f => Y f-Z f) := by
  constructor
  · intro f g hf hg; rw [H.add hf hg,G.add hf hg]; ring
  intro r f hf; rw [H.cmul _ hf,G.cmul _ hf]; ring

theorem scale (H : Acts Y) (a : ℝ) : Acts (fun f => a*Y f) := by
  constructor
  · intro f g hf hg; rw [H.add hf hg]; ring
  intro r f hf; rw [H.cmul _ hf]; ring

theorem factor (H : Acts Y) (hg : Nice g) : Acts (fun f => Y fun u => g u*f u) := by
  constructor
  · intro f j hf hj; simp only [mul_add]; exact H.add (hg.mul hf) (hg.mul hj)
  intro r f hf
  simp only [mul_left_comm _ r]
  exact H.cmul r (hg.mul hf)

theorem slope (H : Acts Y) : Acts (fun f => Y (deriv f)) := by
  constructor
  · intro f g hf hg
    rw [show deriv (fun x => f x+g x) = fun x => deriv f x+deriv g x from
      funext fun x => deriv_fun_add (hf.smooth.differentiable (by simp) x)
        (hg.smooth.differentiable (by simp) x)]
    exact H.add hf.slope hg.slope
  intro r f hf
  rw [show deriv (fun x => r*f x) = fun x => r*deriv f x from
    funext fun x => deriv_const_mul r (hf.smooth.differentiable (by simp) x)]
  exact H.cmul r hf.slope

theorem oper (H : Acts Y) (hg : Nice g) : Acts (fun f => Y (Tests.oper g f)) := by
  have hh := H.slope.slope.plus (H.factor hg).slope
  have he {f : ℝ → ℝ} (hf : Nice f) : Y (Tests.oper g f) =
      Y (deriv (deriv f))+Y (fun u => g u*deriv f u) := H.add hf.slope.slope (hg.mul hf.slope)
  constructor
  · intro f j hf hj
    rw [he (hf.add hj),he hf,he hj]; exact hh.add hf hj
  intro r f hf; rw [he (hf.cmul r),he hf]; exact hh.cmul r hf

end Tests.Acts

theorem Good.dot_acts (G : Good l K b X) (n : ℕ) : ∀ᶠ p in zone l, Acts (dotMix K b X n p) := by
  filter_upwards [G.mixed_acts] with p hp
  have hh : Nice (Response.field K X p) := nice_regular (Poisson.regular_A G.params.strong) _
  exact (((((hp n).oper hh).minus ((hp n).slope.scale _)).minus
    ((hp (n+1)).slope.scale _)).plus (((hp (n-1)).factor Nice.coord).scale _)).minus
      ((hp n).scale _)

theorem dx_const (hK : 128 ≤ K) (p : ℝ × ℝ) (c : ℝ) :
    Reference.dx K p (fun _ => c) = 0 := by
  have hh : HasDerivAt (fun x => Reference.law K (p.1,x) (fun _ => c))
      (Reference.dx K p (fun _ => c)) p.2 := by
    rw [Reference.law_eq]
    exact Reference.x_derivative hK (Poisson.constant 1) (Nice.const c) _ _
  simp only [Reference.law_const hK] at hh
  exact hh.unique (hasDerivAt_const _ _)

theorem Good.dot_zero (G : Good l K b X) (n : ℕ) (v₀ : Zone ι → ℝ) :
    ∀ᶠ p in zone l, ZeroMass (dotEta K b X v₀ n p) := by
  filter_upwards [G.dot_acts n] with p hp
  have hK := G.params.strong
  have hh : Acts (ref K X p) := Reference.law_acts hK _
  have hx : Acts (ref₁ K X p) :=
    Reference.acts hK (Reference.regular_diff hK _ (Poisson.constant _)) _
  refine ⟨hp.minus ((hh.scale _).plus ((hx.scale _).scale _)),?_⟩
  intro c
  have he : dotMix K b X n p (fun _ => c) = c*dotMass K b X n p := by
    simpa only [mul_one,dotMass] using hp.cmul c (Nice.const 1)
  rw [dotEta,he,ref₁,dx_const hK,ref,Reference.law_const hK]
  ring
end KineticCanards.Response
