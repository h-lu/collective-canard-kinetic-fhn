module
public import Solution.PairedMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact mixed-moment hierarchy in the normalized voltage coordinates. -/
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


def test (n : ℕ) (f : ℝ → ℝ) (z : Plane) := V z^n*f (U z)

theorem probe_test (n : ℕ) (hf : Nice f) : Probe (test n f) :=
  (probeV.pow n).mul (hf.probe.comp (axis 0))

theorem dV_power (n : ℕ) (p v : Plane) :
    D₁ (fun z => V z^n) p v = n*V p^(n-1)*V v := by
  apply once (probeV.pow n).smooth
  simp only [show ∀ p, V p = axis 1 p from fun _ => rfl,map_add,map_smul,smul_eq_mul]
  simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (axis 1 v)).const_add (axis 1 p)).pow n

theorem ddV_power (n : ℕ) (p : Plane) : D₂ (fun z => V z^n) p (point 1 0) = 0 := by
  apply twice (probeV.pow n).smooth
  simp only [dV_power,show V (point 1 0) = 0 from rfl,mul_zero]
  exact hasDerivAt_const _ _

theorem dU_test (hf : Nice f) (p v : Plane) :
    D₁ (fun z => f (U z)) p v = deriv f (U p)*U v :=
  (hf.probe.comp_one (axis 0) p v).trans (hf.first _ _)
theorem ddU_test (hf : Nice f) (p : Plane) :
    D₂ (fun z => f (U z)) p (point 1 0) = deriv (deriv f) (U p) := by
  have hh := (hf.probe.comp_two (axis 0) p (point 1 0)).trans (hf.second _ _)
  simpa only [show axis 0 (point 1 0) = 1 from rfl,one_pow,mul_one] using! hh

theorem centered_field (K σ x j r : ℝ) (p : Plane) :
    driftU K σ x j (U p) (r*V p) = Poisson.A K ((σ,x),U p)-(j+Tilt.center K (σ,x))-r*V p := by
  unfold driftU damp Poisson.A; dsimp; ring

theorem mixed_generator (n : ℕ) (hf : Nice f) (K b r σ x j : ℝ) (p : Plane) :
    infinitesimal K b r σ x j (test n f) p =
      test n (oper (fun u => Poisson.A K ((σ,x),u)) f) p -
      (j+Tilt.center K (σ,x))*test n (deriv f) p -
      r*test (n+1) (deriv f) p +
      n*r*test (n-1) (fun u => u*f u) p -
      n*r^2*b*test n f p := by
  have hu : Probe (fun z => f (U z)) := hf.probe.comp (axis 0)
  have hv : Probe (fun z => V z^n) := probeV.pow n
  unfold infinitesimal test
  rw [hv.mul_one hu,hv.mul_two hu,dV_power,dV_power,dU_test hf,dU_test hf,ddV_power,ddU_test hf]
  rw [show V (point 1 0) = 0 from rfl,show V (drift K b r σ x j p) = r*U p-r^2*b*V p from rfl,
    show U (drift K b r σ x j p) = _ from centered_field K σ x j r p]
  unfold oper
  cases n with
  | zero => simp; ring
  | succ n =>
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
    ring

def dotMix (K b : ℝ) (X : ι → Slice) (n : ℕ) (p : Zone ι) (f : ℝ → ℝ) :=
  let r := lift (root X) p
  let m := fun i => mix K b X i p
  m n (oper (field K X p) f) - lagForce K b X p*m n (deriv f) - r*m (n+1) (deriv f) +
    n*r*m (n-1) (fun u => u*f u) - n*r^2*b*m n f
def dotMass (K b : ℝ) (X : ι → Slice) (n : ℕ) (p : Zone ι) := dotMix K b X n p (fun _ => 1)

theorem Good.equation (G : Good l K b X) :
    ∀ᶠ p in zone l, ∀ n f, Nice f →
      mean (marginal K b X p) (infinitesimal K b (lift (root X) p) (lift (sigma X) p)
        (stateX X p) (forceIn K b X p) (test n f)) = dotMix K b X n p f := by
  filter_upwards [G.lag_eq,G.cost] with p he hc
  intro n f hf
  have hm := hc.full
  have hg : Nice (Response.field K X p) := nice_regular (Poisson.regular_A G.params.strong) _
  have h₁ := (probe_test n (hg.oper hf)).basic
  have h₂ := (Moderate.const (forceIn K b X p + Tilt.center K (env X p))).mul
    (probe_test n hf.slope).basic
  have h₃ := (Moderate.const (lift (root X) p)).mul (probe_test (n+1) hf.slope).basic
  have h₄ := (Moderate.const (n*lift (root X) p)).mul (probe_test (n-1) (Nice.coord.mul hf)).basic
  have h₅ := (Moderate.const (n*lift (root X) p^2*b)).mul (probe_test n hf).basic
  unfold dotMix
  dsimp only
  rw [he]
  refine (mean_congr _ (mixed_generator n hf _ _ _ _ _ _)).trans ?_
  erw [hm.sub (((h₁.sub h₂).sub h₃).add h₄) h₅,hm.add ((h₁.sub h₂).sub h₃) h₄,
    hm.sub (h₁.sub h₂) h₃,hm.sub h₁ h₂,mean_mul,mean_mul,mean_mul,mean_mul]
  rfl

end KineticCanards.Response
