module
public import Solution.InnerStage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two self-consistent histories with a common positive diffusion coefficient. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Circuit
open Variance Speed Passage Passage.Stage Response
open EvenDescent (right right_smooth right_deriv)


variable {K b Rm L A ρ s t : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {j : Stage} {n : ℕ}

variable {X Y : ι → Tape}

namespace Core
open Speed.Seam
variable {a a' c : ℝ} {D u v : ι → ℝ}


structure Study (l : Filter ι) (P : Physical K b Rm) (A L ρ : ℝ) (R r h d D : ι → ℝ)
    (X Y : ι → Tape) : Prop extends Aligned l P A L ρ R r h d X Y where
  diffusion : ∀ᶠ i in l, (X i).σ^2 = D i ∧ (Y i).σ^2 = D i ∧ 0 < D i
  scale : (fun i => r i^2) =O[l] D

def ε (r : ι → ℝ) (i : ι) := (r i)^2
def noiseSq (X : ι → Tape) (p : Zone ι) := (X p.1).σ^2
def unit (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  Response.clock (slices P ρ r X) p*(r p.1)^2
def normLag (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  lag K b (slices P ρ r X) p/(r p.1)^2
def normHeat (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  heat P ρ r X p/(r p.1)^2
def vel (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  speed P ρ r X p/(r p.1)^2
def fade (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  normLag P ρ r X p-P.lag (pointAt P ρ r X p)*misses P ρ r X p-
    P.C (pointAt P ρ r X p) (temp P ρ r X p)
def err (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  misses P ρ r X p-(r p.1)^2*P.B₁ (pointAt P ρ r X p)

def correction (P : Physical K b Rm) (e : ℝ) (p : ℝ × ℝ) (T : ℝ) :=
  P.C p T+e*(P.lag p*P.B₁ p)
def correctionZ (P : Physical K b Rm) (e : ℝ) (p : ℝ × ℝ) (T : ℝ) :=
  P.Cz p T+e*right (fun z => P.lag z*P.B₁ z) p

def corrected (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  (P.F (pointAt P ρ r X p)^2-relativeY P ρ r X p)/r p.1^2-
    P.B b (pointAt P ρ r X p)-r p.1^2*P.B₁ (pointAt P ρ r X p)+
    noiseSq X p*correction P (r p.1^2) (pointAt P ρ r X p) (temp P ρ r X p)
def current (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  let z := pointAt P ρ r X p
  let T := temp P ρ r X p
  (-misses P ρ r X p)*(b+right (P.B b) z)-r p.1^2*vel P ρ r X p*right P.B₁ z+
    noiseSq X p*(b*normLag P ρ r X p+vel P ρ r X p*correctionZ P (r p.1^2) z T+
      normHeat P ρ r X p*P.lagSlope z)

def drive (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  offset P ρ r X (slot p)-P.planar (X p.1).σ
def flux (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  P.jv (pointAt P ρ r X p)*err P ρ r X p+
    r p.1^2*(drive P ρ r X p+current P ρ r X p)

theorem decompose (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :
    corrected P ρ r X p = P.m (pointAt P ρ r X p)*err P ρ r X p-noiseSq X p*fade P ρ r X p := by
  simp only [corrected,err,fade,Physical.m,correction,relativeY,misses,normLag,noiseSq,
    div_eq_mul_inv,show (pointAt P ρ r X p).1 = (X p.1).σ from rfl]
  ring

end Core
end KineticCanards.Circuit
