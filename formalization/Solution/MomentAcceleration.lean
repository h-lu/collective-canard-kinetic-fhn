module
public import Solution.OperatorPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Twice differentiating the fixed-test hierarchy in a physical clock. -/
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


theorem Along.slope (H : Along l X M N) : Along l X
    (fun p f => M p (deriv f)) (fun p f => N p (deriv f)) :=
  H.mono fun _ h _ hf => h _ hf.slope
theorem Along.coord (H : Along l X M N) : Along l X
    (fun p f => M p (fun u => u*f u)) (fun p f => N p (fun u => u*f u)) :=
  H.mono fun _ h _ hf => h _ (Nice.coord.mul hf)
theorem Along.left (H : Along l X M N) (d : ι → ℝ) :
    Along l X (fun p f => lift d p*M p f) (fun p f => lift d p*N p f) := by
  simpa only [zero_mul,zero_add] using H.mul (Moving.base d)

def ddMass (K b : ℝ) (X : ι → Slice) (n : ℕ) (p : Zone ι) :=
  n*radial X p*dotMix K b X (n-1) p id-n*radial X p^2*b*dotMass K b X n p

def ddLoad (K b : ℝ) (X : ι → Slice) (v₀ : Zone ι → ℝ) (n : ℕ) (p : Zone ι) (f : ℝ → ℝ) :=
  v₀ p*L₁ K X (eta K b X n) p f -
    (dotForce K b X v₀ p*mix K b X n p (deriv f)+lagForce K b X p*dotMix K b X n p (deriv f))-
    radial X p*dotMix K b X (n+1) p (deriv f)+
    n*radial X p*dotMix K b X (n-1) p (fun u => u*f u)-n*radial X p^2*b*dotMix K b X n p f

def ddMix (K b : ℝ) (X : ι → Slice) (v₀ : Zone ι → ℝ) (n : ℕ) (p : Zone ι) (f : ℝ → ℝ) :=
  L K X (dotEta K b X v₀ n) p f+ddLoad K b X v₀ n p f

def ddRef (K b : ℝ) (X : ι → Slice) (v₀ a₀ : Zone ι → ℝ) (n : ℕ) (p : Zone ι) (f : ℝ → ℝ) :=
  ddMass K b X n p * ref K X p f+dotMass K b X n p*(v₀ p*ref₁ K X p f)+
    (dotMass K b X n p*(v₀ p*ref₁ K X p f)+
      mass K b X n p*(a₀ p*ref₁ K X p f+v₀ p*(v₀ p*ref₂ K X p f)))
def ddEta (K b : ℝ) (X : ι → Slice) (v₀ a₀ : Zone ι → ℝ) (n : ℕ) (p : Zone ι) (f : ℝ → ℝ) :=
  ddMix K b X v₀ n p f - ddRef K b X v₀ a₀ n p f

namespace Good
variable (H : Good l K b X)
include H

theorem dd_mass (n : ℕ) : Moving l X (dotMass K b X n) (ddMass K b X n) := by
  have hm := ((H.along (n-1)).eval Nice.coord).left (fun y => n*root X y)
  have hn := (H.mass_derivative n).left (fun y => n*root X y^2*b)
  exact (hm.sub hn).congr ((H.dot_mass n).mono fun _ he => he.symm) .rfl

theorem twice (hx : Moving l X (stateX X) v₀) (n : ℕ) :
    Along l X (dotMix K b X n) (ddMix K b X v₀ n) := by
  have he := H.balanced hx n
  have hg := he.along.generator hx (he.zero.mono fun _ h => h.toActs)
    ((H.dot_zero n v₀).mono fun _ h => h.toActs) H.params.strong
  have hm : Moving l X (lagForce K b X) (dotForce K b X v₀) :=
    (H.lag_flow hx).left (sigma X)
  have hh := ((((hg.sub ((H.along n).slope.mul hm)).sub
    ((H.along (n+1)).slope.left (root X))).add
    ((H.along (n-1)).coord.left (fun y => n*root X y))).sub
    ((H.along n).left (fun y => n*root X y^2*b)))
  refine hh.congr (Eventually.of_forall fun p f hf => ?_) (Eventually.of_forall fun p f _ => ?_)
  · rw [extra_eq H.params.strong _ _ _ _ hf]
    unfold extra radial lift; ring
  unfold ddMix ddLoad radial lift; ring

theorem dd_eta (hx : Moving l X (stateX X) v₀) (hv : Moving l X v₀ a₀) (n : ℕ) :
    Along l X (dotEta K b X v₀ n) (ddEta K b X v₀ a₀ n) :=
  (H.twice hx n).sub (((hx.ref H.params.strong).mul (H.dd_mass n)).add
    (((hx.ref₁ H.params.strong).mul hv).mul (H.mass_derivative n)))

end Good

theorem dd_forcing (K b : ℝ) (X : ι → Slice) (v₀ a₀ : Zone ι → ℝ) (n : ℕ) (p : Zone ι) (f : ℝ → ℝ) :
    ddLoad K b X v₀ n p f-ddRef K b X v₀ a₀ n p f =
    forcing K X (dotEta K b X v₀ n) (ddEta K b X v₀ a₀ n) p f := by
  unfold forcing ddEta ddMix
  ring
end KineticCanards.Response
