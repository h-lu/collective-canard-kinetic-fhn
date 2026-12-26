module
public import Solution.AlongPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Evolution of the mixed moments after subtraction of instantaneous equilibrium. -/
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


variable {v₀ : Zone ι → ℝ}

def dotEta (K b : ℝ) (X : ι → Slice) (v : Zone ι → ℝ) (n : ℕ)
    (p : Zone ι) (f : ℝ → ℝ) :=
  dotMix K b X n p f - (dotMass K b X n p*ref K X p f+mass K b X n p*(v p*ref₁ K X p f))

theorem Along.sub (H : Along l X M N) (G : Along l X P Q) :
    Along l X (fun p f => M p f-P p f) (fun p f => N p f-Q p f) := by
  filter_upwards [H,G] with y hy hg
  intro f hf
  obtain ⟨hh,hu⟩ := hy f hf
  obtain ⟨hi,hv⟩ := hg f hf
  refine ⟨fun i => congrArg₂ (· - ·) (hh i) (hi i),fun i =>
    ⟨(hu i).cont.sub (hv i).cont,fun s hs => ?_⟩⟩
  exact (((hu i).deriv s hs).sub ((hv i).deriv s hs)).congr_deriv (mul_sub ..).symm

theorem Along.add (H : Along l X M N) (G : Along l X P Q) :
    Along l X (fun p f => M p f+P p f) (fun p f => N p f+Q p f) := by
  filter_upwards [H,G] with y hy hg
  intro f hf
  obtain ⟨hh,hu⟩ := hy f hf
  obtain ⟨hi,hv⟩ := hg f hf
  refine ⟨fun i => congrArg₂ (· + ·) (hh i) (hi i),fun i =>
    ⟨(hu i).cont.add (hv i).cont,fun s hs => ?_⟩⟩
  exact (((hu i).deriv s hs).add ((hv i).deriv s hs)).congr_deriv (mul_add ..).symm

theorem Along.mul {s t : Zone ι → ℝ} (H : Along l X M N) (G : Moving l X s t) :
    Along l X (fun p f => s p*M p f) (fun p f => t p*M p f+s p*N p f) := by
  filter_upwards [H,G] with y hy hg
  intro f hf
  obtain ⟨hi,hv⟩ := hy f hf
  refine ⟨fun i => congrArg₂ (· * ·) (hg.1 i) (hi i),fun i =>
    ⟨(hg.2 i).cont.mul (hv i).cont,fun r hr => ?_⟩⟩
  exact (((hg.2 i).deriv r hr).mul ((hv i).deriv r hr)).congr_deriv (by unfold series; ring)

theorem Moving.reference (H : Moving l X (stateX X) v₀) (hK : 128 ≤ K)
    {F₀ : (ℝ × ℝ) × ℝ → ℝ} (h : Poisson.Regular F₀) :
    Along l X (fun p => Reference.apply K F₀ (env X p))
      (fun p f => v₀ p*Reference.apply K (Reference.diff K (0,1) F₀) (env X p) f) := by
  filter_upwards [H] with y hy
  intro f hf
  let g (x : ℝ) := Reference.apply K F₀ (sigma X y,x) f
  have hd := Reference.x_derivative hK h hf (sigma X y)
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  refine ⟨fun i => congrArg g (hy.1 i),fun i =>
    ⟨hc.comp_continuousOn (hy.2 i).cont,fun t ht => ?_⟩⟩
  exact ((hd _).comp t ((hy.2 i).deriv t ht)).congr_deriv (by unfold env series lift; dsimp; ring)

theorem Moving.ref (H : Moving l X (stateX X) v₀) (hK : 128 ≤ K) :
    Along l X (Response.ref K X) (fun p f => v₀ p*ref₁ K X p f) := by
  unfold Response.ref
  rw [Reference.law_eq]
  exact H.reference hK (Poisson.constant 1)

theorem Moving.ref₁ (H : Moving l X (stateX X) v₀) (hK : 128 ≤ K) :
    Along l X (Response.ref₁ K X) (fun p f => v₀ p*ref₂ K X p f) :=
  H.reference hK (Reference.regular_diff hK _ (Poisson.constant 1))

theorem Good.balanced (G : Good l K b X) (H : Moving l X (stateX X) v₀) (n : ℕ) :
    Balanced l X (eta K b X n) (dotEta K b X v₀ n) :=
  ⟨⟨_,G.local_eta n⟩,G.eta_mass n,
    (G.along n).sub ((H.ref G.params.strong).mul ((G.along n).eval (Nice.const 1)))⟩

theorem Good.dot_mass (G : Good l K b X) (n : ℕ) :
    ∀ᶠ p in zone l, dotMass K b X n p =
      n*lift (root X) p*mix K b X (n-1) p id - n*lift (root X) p^2*b*mass K b X n p := by
  filter_upwards [G.mixed_acts] with p hp
  have hz (g : ℝ → ℝ) : oper g (fun _ => 1) = (fun _ => 0) := by funext u; simp [oper]
  simp only [dotMass,dotMix,hz,deriv_const',mul_zero,(hp _).zero,sub_zero,zero_add,mul_one,mass]
  rfl

theorem Good.mass_derivative (G : Good l K b X) (n : ℕ) :
    Moving l X (mass K b X n) (dotMass K b X n) :=
  (G.along n).eval (Nice.const _)

end KineticCanards.Response
