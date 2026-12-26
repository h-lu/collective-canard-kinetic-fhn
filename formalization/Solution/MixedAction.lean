module
public import Solution.MixedBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Voltage expectations weighted by recovery powers and their centered versions. -/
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


def mix (K b : ℝ) (X : ι → Slice) (n : ℕ) (p : Zone ι) :=
  Mixed (marginal K b X p) U (fun z => V z^n)
def mass (K b : ℝ) (X : ι → Slice) (n : ℕ) (p : Zone ι) := mix K b X n p (fun _ => 1)
def ref (K : ℝ) (X : ι → Slice) (p : Zone ι) := Reference.law K (env X p)
def ref₁ (K : ℝ) (X : ι → Slice) (p : Zone ι) := Reference.dx K (env X p)
def ref₂ (K : ℝ) (X : ι → Slice) (p : Zone ι) := Reference.dxx K (env X p)
def eta (K b : ℝ) (X : ι → Slice) (n : ℕ) (p : Zone ι) (f : ℝ → ℝ) :=
  mix K b X n p f - mass K b X n p * ref K X p f
def lag (K b : ℝ) (X : ι → Slice) (p : Zone ι) :=
  eta K b X 0 p (fun u => Poisson.H (env X p,u))
def lagForce (K b : ℝ) (X : ι → Slice) (p : Zone ι) := lift (sigma X) p*lag K b X p

theorem mix_eq (K b : ℝ) (X : ι → Slice) (n : ℕ) (p : Zone ι) (f : ℝ → ℝ) :
    mix K b X n p f = mean (marginal K b X p) (fun z => V z^n*f (U z)) := rfl

theorem mass_eq (K b : ℝ) (X : ι → Slice) (n : ℕ) (p : Zone ι) :
    mass K b X n p = mean (marginal K b X p) (fun z => V z^n) := by
  simp only [mass,mix_eq,mul_one]

theorem mass_zero (K b : ℝ) (X : ι → Slice) (p : Zone ι) : mass K b X 0 p = 1 := by
  simp only [mass_eq,pow_zero,mean_const]

theorem mix_zero (K b : ℝ) (X : ι → Slice) (p : Zone ι) (f : ℝ → ℝ) :
    mix K b X 0 p f = mean (marginal K b X p) (fun z => f (U z)) := by
  simp only [mix_eq,pow_zero,one_mul]

theorem Good.mass_one (H : Good l K b X) : ∀ᶠ p in zone l, mass K b X 1 p = 0 :=
  zone_iff.mpr (H.center.mono fun y hy i t ht => by
    rw [mass_eq]; simpa only [pow_one] using! (hy i t ht).2)

theorem Good.eta_one (H : Good l K b X) : ∀ᶠ p in zone l, ∀ f, eta K b X 1 p f = mix K b X 1 p f :=
  H.mass_one.mono fun p hp f => by rw [eta,hp,zero_mul,sub_zero]

theorem ref_regular {F₀ : (ℝ × ℝ) × ℝ → ℝ} (K : ℝ) (X : ι → Slice) (p : Zone ι) :
    ref K X p (fun u => F₀ (env X p,u)) = Poisson.E K F₀ (env X p) :=
  Poisson.E_congr K (fun _ => rfl)

theorem Good.lag_eq (H : Good l K b X) :
    ∀ᶠ p in zone l, lagForce K b X p = forceIn K b X p+Tilt.center K (env X p) := by
  apply zone_iff.mpr
  filter_upwards [H.uncut] with y hy
  intro i t ht
  have he : forceIn K b X (y,i,t) = lift (sigma X) (y,i,t) *
      mean (marginal K b X (y,i,t)) (fun z => Poisson.H (env X (y,i,t),U z)) := hy i t ht
  rw [lagForce,lag,eta,mass_zero,one_mul,mix_zero,ref_regular (F₀ := Poisson.H),
    Poisson.H_mean H.params.strong,he,Tilt.center_correction H.params.strong]
  simp only [env]; ring

theorem Full.mixed_acts {μ : ProbabilityMeasure Plane} (h : Full μ) (n : ℕ) :
    Acts (Mixed μ U (fun z => V z^n)) := by
  have hm := probeV.basic.pow n
  refine ⟨?_,?_⟩
  · intro f g hf hg
    unfold Mixed
    rw [← h.add (hm.mul (probeU.basic.comp hf.moderate)) (hm.mul (probeU.basic.comp hg.moderate))]
    exact mean_congr _ fun _ => mul_add ..
  intro r f hf
  unfold Mixed
  rw [← mean_mul]
  exact mean_congr _ fun _ => mul_left_comm ..

theorem Good.mixed_acts (H : Good l K b X) :
    ∀ᶠ p in zone l, ∀ n, Acts (mix K b X n p) :=
  H.cost.mono fun _ hp n => hp.full.mixed_acts n

theorem Good.eta_mass (H : Good l K b X) (n : ℕ) :
    ∀ᶠ p in zone l, ZeroMass (eta K b X n p) := by
  filter_upwards [H.mixed_acts] with p hp
  have hr : Acts (ref K X p) := Reference.law_acts H.params.strong _
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro f g hf hg
    simp only [eta,(hp n).add hf hg,hr.add hf hg]
    ring
  · intro r f hf
    simp only [eta,(hp n).cmul r hf,hr.cmul r hf]
    ring
  intro c
  have hh : ref K X p (fun _ => c) = c := Reference.law_const H.params.strong _ _
  rw [eta,hh,mix_eq,mass_eq,mean_mul',sub_self]

end KineticCanards.Response
