module
public import Solution.PairedDrain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Applying the frozen Poisson inverse at an instant of the mixed hierarchy. -/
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


def evaluate (X : ι → Slice) (M : Zone ι → Action) (F₀ : TestFn) (p : Zone ι) :=
  M p (fun u => F₀ (env X p,u))
def umul (F₀ : TestFn) (y : Point) := coord y*F₀ y

theorem reference_eq (K : ℝ) (X : ι → Slice) (p : Zone ι) (F₀ : TestFn) :
    evaluate X (ref K X) F₀ p = Poisson.E K F₀ (env X p) := ref_regular K X p

theorem eta_eq (K b : ℝ) (X : ι → Slice) (n : ℕ) (p : Zone ι) (F₀ : TestFn) :
    evaluate X (eta K b X n) F₀ p =
      evaluate X (mix K b X n) F₀ p - mass K b X n p*Poisson.E K F₀ (env X p) := by
  rw [← reference_eq K X p F₀]; rfl

theorem oper_regular (hK : 128 ≤ K) (hf : Regular F₀) (p : Base) :
    oper (fun u => Poisson.A K (p,u)) (fun u => solve K F₀ (p,u)) =
      fun u => F₀ (p,u)-Poisson.E K F₀ p := by
  have hs := regular_solve hK hf
  have he : deriv (fun u => solve K F₀ (p,u)) = fun u => voltage (solve K F₀) (p,u) :=
    funext fun _ => (voltage_deriv hs _ _).deriv
  funext u
  rw [oper,he,(voltage_deriv hs.volt p u).deriv]
  exact congrFun (equation hK hf) (p,u)

theorem Good.inverse (G : Good l K b X) (hf : Regular F₀) (n : ℕ) :
    ∀ᶠ p in zone l,
      evaluate X (eta K b X n) F₀ p =
        evaluate X (dotMix K b X n) (solve K F₀) p+
        lagForce K b X p*evaluate X (mix K b X n) (grad K F₀) p+
        radial X p*evaluate X (mix K b X (n+1)) (grad K F₀) p-
        n*radial X p*evaluate X (mix K b X (n-1)) (umul (solve K F₀)) p+
        n*radial X p^2*b*evaluate X (mix K b X n) (solve K F₀) p := by
  filter_upwards [G.mixed_acts] with p hp
  have hK := G.params.strong
  have hh := nice_regular hf (env X p)
  have he : deriv (fun u => solve K F₀ (env X p,u)) = fun u => grad K F₀ (env X p,u) := by
    rw [← solve_deriv hK hf]; exact funext fun _ => (voltage_deriv (regular_solve hK hf) _ _).deriv
  have hu := (hp n).cmul (Poisson.E K F₀ (env X p)) (Nice.const 1)
  simp only [mul_one] at hu
  rw [eta_eq]
  have ho : oper (Response.field K X p) (fun u => solve K F₀ (env X p,u)) = _ := oper_regular hK hf (env X p)
  simp only [evaluate,dotMix,ho,he,(hp n).sub hh (Nice.const _),
    hu,radial,mass,umul,coord]
  ring

theorem dx_zero (hK : 128 ≤ K) (hf : Regular F₀) (hz : Vanishes K F₀) (p : Base) :
    Reference.dx K p (fun u => F₀ (p,u)) = -Poisson.E K (shiftDir F₀) p := by
  let a := Poisson.E K (Reference.score K (0,1)) p
  have h₁ := regular_adjust hK hf (0,1)
  have hh : Reference.dx K p (fun u => F₀ (p,u)) =
      Poisson.E K (fun y => Poisson.adjust K (0,1) F₀ y-shiftDir F₀ y-a*F₀ y) p := by
    apply E_congr
    intro u
    rw [Reference.diff,Poisson.adjust,Poisson.adjust,
      show paramDir (0,1) (fun _ => 1) = fun _ => 0 from (Nice.const 1).static_par _]
    unfold a Reference.score shiftDir static
    dsimp; ring
  rw [hh,E_sub hK (h₁.sub hf.shift) ((constant _).mul hf),E_sub hK h₁ hf.shift,E_mul,
    (hz.adjusted hK hf _).mean,hz.mean]
  ring
end KineticCanards.Response
