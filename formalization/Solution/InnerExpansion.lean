module
public import Solution.InnerResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact splitting of the forcing into the retained coefficients and higher order terms. -/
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


def driftCoeff (P : Physical K b Rm) (z : ℝ × ℝ) := b+right (P.B b) z
def lagDeriv (P : Physical K b Rm) := right (fun z => P.lag z*P.B₁ z)
def next (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  P.solv (pointAt P ρ r X p) (temp P ρ r X p)

theorem dc_smooth (P : Physical K b Rm) : ContDiff ℝ ∞ (driftCoeff P) :=
  contDiff_const.add (right_smooth (P.b_smooth b))
theorem ld_smooth (P : Physical K b Rm) : ContDiff ℝ ∞ (lagDeriv P) :=
  right_smooth (P.lag_smooth.mul P.B₁_smooth)
theorem cz_smooth (P : Physical K b Rm) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => P.Cz z.1 z.2) :=
  ((right_smooth P.zeroLag_smooth).comp contDiff_fst).add
    (((right_smooth P.slope_smooth).comp contDiff_fst).mul contDiff_snd)
theorem c_smooth (P : Physical K b Rm) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => P.C z.1 z.2) :=
  (P.zeroLag_smooth.comp contDiff_fst).add ((P.slope_smooth.comp contDiff_fst).mul contDiff_snd)
theorem drift_smooth (P : Physical K b Rm) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => P.drift z.1 z.2) :=
  contDiff_const.mul ((P.cs.comp contDiff_fst).sub
    ((contDiff_const.add (P.g_smooth.comp contDiff_fst)).mul contDiff_snd))
theorem solv_smooth (P : Physical K b Rm) :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => P.solv z.1 z.2) :=
  ((contDiff_const.mul (c_smooth P)).add
    (((P.b_smooth b).comp contDiff_fst).mul (cz_smooth P))).add
      ((drift_smooth P).mul (P.slope_smooth.comp contDiff_fst))

def rem (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :=
  current P ρ r X p+r p.1^2*P.planarNext (pointAt P ρ r X p)-noiseSq X p*next P ρ r X p

theorem expansion (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (p : Zone ι) :
    rem P ρ r X p =
      -(err P ρ r X p*driftCoeff P (pointAt P ρ r X p))-
      r p.1^2*misses P ρ r X p*right P.B₁ (pointAt P ρ r X p)+
      noiseSq X p*(b*(P.lag (pointAt P ρ r X p)*misses P ρ r X p+fade P ρ r X p)+
        misses P ρ r X p*P.Cz (pointAt P ρ r X p) (temp P ρ r X p)+
        r p.1^2*vel P ρ r X p*lagDeriv P (pointAt P ρ r X p)+
        (normHeat P ρ r X p-rhs P ρ r X p)*P.lagSlope (pointAt P ρ r X p)) := by
  simp only [rem,current,err,driftCoeff,next,Physical.planarNext,Physical.solv,
    rhs,correctionZ,lagDeriv,fade,vel,misses]
  ring

namespace Study
variable (H : Study l P A L ρ R r h d D X Y)
include H

theorem err_order (_hj : j.rising = true) (ha : Band a)
    (he : ε r =O[l] w) (hm : Estimate l d j a (misses P ρ r X) (misses P ρ r Y) (base w)) :
    Estimate l d j a (err P ρ r X) (err P ρ r Y) (base w) :=
  hm.sub ((Twin.same (bO he a)).mul_bdd ((H.pt j ha).smooth P.B₁_smooth))

theorem precise (hj : j.rising = true) (ha : Band a)
    (he : Estimate l d j a (err P ρ r X) (err P ρ r Y) (fun p => base r p*base D p)) :
    Estimate l d j a (rem P ρ r X) (rem P ρ r Y) (fun p => base r p*base D p) := by
  have hz := H.pt j ha
  have hm := H.misses_order hj ha
  have hε := Twin.same (d := base d) (bO (ε_r H.left.zoom) a)
  have hl := ((hz.smooth P.lag_smooth).times hm).add ((H.lag_rem hj ha).trans (bO (ε_r H.left.zoom) a))
  have ht := hm.mul_bdd ((hz.pair (H.tmp j ha)).smooth (cz_smooth P))
  have hv := (hε.mul_bdd (H.vel_bdd hj ha)).mul_bdd (hz.smooth (ld_smooth P))
  have hh := ((H.var_rem hj ha).trans (bO (ε_r H.left.zoom) a)).mul_bdd (hz.smooth P.slope_smooth)
  have hu := (H.noise_sq j ha).mul ((((hl.const_mul b).add ht).add hv).add hh)
  have hp := ((Twin.same (bO H.scale a)).mul hm).mul_bdd (hz.smooth (right_smooth P.B₁_smooth))
  have hd := (he.mul_bdd (hz.smooth (dc_smooth P))).neg
  refine ((hd.sub (hp.rhs (Eventually.of_forall fun _ => mul_comm ..))).add
    (hu.rhs (Eventually.of_forall fun _ => mul_comm ..))).congr
    (Eventually.of_forall fun _ => (expansion P _ _ _ _).symm)
    (Eventually.of_forall fun _ => (expansion P _ _ _ _).symm)
end Study
end Core
end KineticCanards.Circuit
