module
public import Solution.WindowWidth
import Mathlib.Tactic.Positivity

/-! Interface between fitting the excursions and choosing the cell
parameter. All constraints at this stage are imposed at prescribed D.
The fitted offset is still an output of each excursion. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Branch
variable {K b Rm a ε D E R S c C d M η : ℝ}

def band (M Rm ε : ℝ) := Icc (M*ε^(1/6:ℝ)) Rm

def broad (Rm ε : ℝ) := Icc (ε^(1/6:ℝ)) Rm

theorem band_sub (hm : 1 ≤ M) (he : 0 < ε) : band M Rm ε ⊆ broad Rm ε :=
  Icc_subset_Icc_left (le_mul_of_one_le_left (by positivity) hm)

theorem broad_pos (he : 0 < ε) (hr : R ∈ broad Rm ε) : 0 < R :=
  (rpow_pos_of_pos he _).trans_le hr.1

structure Model where
  drift : ℝ → ℝ → ℝ
  cycle : ℝ → ℝ → Cycle

namespace Model
variable (B : Model)

def cell (K b ε D R : ℝ) := Tilt.offset K b D - ε*B.drift D R
def error (K D R : ℝ) := (B.cycle D R).osc - (R + Tilt.landing K D R)
def peak (D R : ℝ) := (B.cycle D R).μ (B.cycle D R).peak
def path (p : ℝ × ℝ × ℝ) := asP2 ((B.cycle p.1 p.2.1).μ (p.2.2 * (B.cycle p.1 p.2.1).P))

def diff (K b a ε d R : ℝ) := root K b a ε d (fun D => B.drift D R)
def select (K b a ε d R : ℝ) := B.cycle (B.diff K b a ε d R) R

end Model

structure Shape (K b d ε D R : ℝ) (B : Model) : Prop where
  fixed : (B.cycle D R).D = D
  split : (B.cycle D R).peak ∈ Ioo 0 (B.cycle D R).P
  periodic : Function.Periodic (B.cycle D R).μ (B.cycle D R).P
  solves : FP K b (B.cell K b ε D R) ε D univ (B.cycle D R).μ
  peak : (B.cycle D R).z (Tilt.geometry K b d) (B.cycle D R).peak = R
  trough : (B.cycle D R).z (Tilt.geometry K b d) 0 < 0
  inc : StrictMonoOn ((B.cycle D R).z (Tilt.geometry K b d)) (Icc 0 (B.cycle D R).peak)
  dec : StrictAntiOn ((B.cycle D R).z (Tilt.geometry K b d))
    (Icc (B.cycle D R).peak (B.cycle D R).P)

structure Excursions (K b d Rm ε c C : ℝ) (B : Model) : Prop where
  drift : ∀ D ∈ slab K b d ε, ∀ R ∈ broad Rm ε,
    B.drift D R ∈ Icc (center b/2) (2*center b)
  coarse : ∀ D ∈ slab K b d ε, ∀ E ∈ slab K b d ε, ∀ R ∈ broad Rm ε,
    |B.drift D R - B.drift E R| ≤ C * |√D-√E|
  shape : ∀ D ∈ slab K b d ε, ∀ R ∈ broad Rm ε, Shape K b d ε D R B
  period : ContinuousOn (fun p : ℝ × ℝ => (B.cycle p.1 p.2).P) (slab K b d ε ×ˢ broad Rm ε)
  path : ContinuousOn B.path (slab K b d ε ×ˢ broad Rm ε ×ˢ Icc (0:ℝ) 1)
  amp : ∀ D ∈ slab K b d ε, ∀ R ∈ broad Rm ε,
    |B.error K D R| ≤ C*ε*|log ε| / R
  ampR : ∀ D ∈ slab K b d ε, ∀ R ∈ broad Rm ε, ∀ S ∈ broad Rm ε, R < S →
    |B.error K D S - B.error K D R| ≤ (S-R)/4
  ampD : ∀ D ∈ slab K b d ε, ∀ E ∈ slab K b d ε, ∀ R ∈ broad Rm ε,
    |B.error K D R - B.error K E R| ≤ C * |√D-√E|
  near : ∀ D ∈ slab K b d ε, ∀ R ∈ broad Rm ε, ∀ hK : 128 ≤ K, ∀ hD : 0 < D,
    let q := B.cycle D R
    ∀ t ∈ Icc 0 q.P, W₂ (q.μ t) (Gibbs.base hK hD (Tilt.fold K D)) ≤ C*R
  rise : ∀ D ∈ slab K b d ε, ∀ R ∈ broad Rm ε, ∀ hK : 128 ≤ K, ∀ hD : 0 < D,
    let q := B.cycle D R
    ∀ t ∈ Icc 0 q.peak, W₂ (q.μ t) (Gibbs.base hK hD (x (q.μ t))) ≤ C*√(ε*D)
  history : ∀ D ∈ slab K b d ε, ∀ R ∈ broad Rm ε,
    Nonempty (History.Input K b (B.cell K b ε D R) ε D R c C (B.drift D) (B.peak D R))

end KineticCanards.Branch
