module
public import Solution.InnerExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Initial bounds for the source, the corrected speed and the lag remainder. -/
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

namespace Study
variable (H : Study l P A L ρ R r h d D X Y)
include H


theorem coarse (hj : j.rising = true) (ha : Band a) (hw : D =O[l] w)
    (hm : Estimate l d j a (misses P ρ r X) (misses P ρ r Y) (base w)) :
    Estimate l d j a (current P ρ r X) (current P ρ r Y) (base w) := by
  have hz := H.pt j ha
  have hv := H.vel_bdd hj ha
  have hc := ((hz.pair (H.tmp j ha)).smooth (cz_smooth P)).add
    ((Twin.same (bB (ε_one H.left.zoom) a)).times (hz.smooth (ld_smooth P)))
  have hu := ((H.lag_bdd hj ha).const_mul b).add (hv.times hc)
  have ht := hu.add ((H.heat_bdd hj ha).times (hz.smooth P.slope_smooth))
  have he := ((Twin.same (bO (show ε r =O[l] w from H.scale.trans hw) a)).mul_bdd hv).mul_bdd
    (hz.smooth (right_smooth P.B₁_smooth))
  exact ((hm.neg.mul_bdd (hz.smooth (dc_smooth P))).sub he).add
    (((H.noise_sq j ha).trans (bO hw a)).mul_bdd ht)

theorem nuisance (hj : j.rising = true) (ha : Band a) :
    Estimate l d j a (fun p => noiseSq X p*fade P ρ r X p)
      (fun p => noiseSq Y p*fade P ρ r Y p) (fun p => base (ε r) p*base D p) :=
  ((H.noise_sq j ha).mul (H.lag_rem hj ha)).rhs (Eventually.of_forall fun _ => mul_comm ..)

theorem initial_order (hj : j.rising = true) (ha : Band a) :
    Estimate l d j a (corrected P ρ r X) (corrected P ρ r Y) (fun _ => 1) := by
  have he := (H.err_order hj ha (ε_r H.left.zoom) (H.misses_order hj ha)).trans
    (bB H.left.zoom.rb a)
  have hn := (H.nuisance hj ha).trans
    ((bB (ε_one H.left.zoom) a).right_order (bB H.db a))
  exact ((((H.pt j ha).smooth P.mass_smooth).times he).sub hn).congr
    (Eventually.of_forall fun _ => (decompose P _ _ _ _).symm)
    (Eventually.of_forall fun _ => (decompose P _ _ _ _).symm)

theorem boundary (hj : j.rising = true) (ha : a ∈ Ioo (3/4:ℝ) 1)
    (hw : (fun i => ε r i*D i) =O[l] w) :
    Twin (rows l) (row d) (fun i => (patch P ρ r X j i).Y a)
      (fun i => (patch P ρ r Y j i).Y a) (fun i => row w i*(N R r i)^4) := by
  have ht : (fun _ => (1:ℝ)) =O[l] fun i => w i*count R r i^4 := by
    have hh := ((isBigO_refl (ε r) l).mul H.scale).trans hw
    refine (IsBigO.by_pos (H.left.zoom.thick.mono fun _ hi => ⟨zero_le_one,hi⟩)).trans ?_
    refine (hh.mul (isBigO_refl (fun i => count R r i^4) l)).congr'
      (Eventually.of_forall fun i => ?_) .rfl
    unfold ε
    ring
  have hc : Band (3/4:ℝ) := by constructor <;> norm_num
  have hp : Tendsto (fun i : ι × ℕ => (i,a)) (rows l) (near l (3/4)) := by
    apply across_at
    exact Eventually.of_forall fun _ => ⟨ha.1,ha.2⟩
  exact ((H.initial_order hj hc).comp hp).trans (ht.comp_tendsto (rows_fst l))
end Study
end Core
end KineticCanards.Circuit
