module
public import Solution.InnerScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The scaled measure remainders and the initial bound on the corrected speed. -/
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


theorem inner_range (H : Admissible l P A L ρ R r h X) (j : Stage) (ha : Band a) :
    ∀ᶠ p in near l a, scan j (zed P ρ r X) p ∈ Ioo (-1:ℝ) Rm := by
  filter_upwards [(near_rows l a).eventually (H.solved.valid.endpoint j),mem l a] with p hp ht
  have he : extent P ρ r X j p.1 ∈ Ioc (0:ℝ) 2 := hp.1
  have hs : 1-p.2^2 ∈ Ioo (0:ℝ) (1/2) :=
    ⟨by nlinarith [(ha.mem ht).1,ht.2],by nlinarith [ha.1,ht.1]⟩
  have hh : |scan j (zed P ρ r X) p| < 1 := by
    rw [site_z,abs_mul,abs_mul,j.abs_sign,one_mul,abs_of_pos hs.1,abs_of_pos he.1]
    nlinarith [he.2,hs.1,hs.2]
  exact ⟨(abs_lt.mp hh).1,lt_trans (abs_lt.mp hh).2 P.radius.1⟩

theorem fade_eq (H : Admissible l P A L ρ R r h X) (j : Stage) (ha : Band a) :
    (fun p => lagResidual K b (slices P ρ r X) (speed P ρ r X) (site j p)/base r p^2)
      =ᶠ[near l a] scan j (fade P ρ r X) := by
  filter_upwards [inner_range H j ha,(near_fst l a).eventually H.zoom.rp,
    (H.sigma_limit.comp (near_fst l a)).eventually P.slope_eq] with p hi hp hs
  have hh : P.lagSlope (pointAt P ρ r X (site j p)) =
      Poisson.C₁ K (env (slices P ρ r X) (site j p)) := hs _ hi
  let z := site j p
  change (lag K b (slices P ρ r X) z-speed P ρ r X z*P.lag (pointAt P ρ r X z)-
    r z.1^2*(Poisson.C₀ K (P.base (pointAt P ρ r X z))+
    Poisson.C₁ K (env (slices P ρ r X) z)*temp P ρ r X z))/r z.1^2 = fade P ρ r X z
  change 0 < r z.1 at hp
  change P.lagSlope (pointAt P ρ r X z) = Poisson.C₁ K (env (slices P ρ r X) z) at hh
  rw [fade,normLag,misses,Physical.C,Physical.zeroLag,hh]
  field_simp
  ring

namespace Study
variable (H : Study l P A L ρ R r h d D X Y)
include H

theorem lag_rem (hj : j.rising = true) (ha : Band a) :
    Estimate l d j a (fade P ρ r X) (fade P ρ r Y) (base (ε r)) := by
  have hs := H.accelerating.lag_expansion.comp (near_site l j ha)
  have hx := ((H.coupled.rising hj).inlet.comp_tendsto (near_up l ha))
  have hu : scan j (secondary L R r) =O[near l a] fun p => base r p^4 :=
    ((isBigO_refl (fun p => base r p^4) _).right_order hx).congr'
      (Eventually.of_forall fun p => (site_size hj p).2.symm) .rfl
  have hb := ε_div' (U := lagResidual K b (slices P ρ r X) (speed P ρ r X))
    (V := lagResidual K b (slices P ρ r Y) (speed P ρ r Y)) (j := j)
    (d := d) H.left.zoom (hs.trans hu)
  exact hb.congr (fade_eq H.left j ha) (fade_eq H.right j ha)

theorem var_rem (hj : j.rising = true) (ha : Band a) :
    Estimate l d j a (fun p => normHeat P ρ r X p-rhs P ρ r X p)
      (fun p => normHeat P ρ r Y p-rhs P ρ r Y p) (base (ε r)) := by
  have hd : ∀ᶠ p in near l a, 0 < r (site j p).1 := (near_fst l a).eventually H.left.zoom.rp
  have ht : Estimate l d j a (excess P ρ r X) (excess P ρ r Y) (fun p => base r p^4) := by
    refine (H.residual.comp (near_site l j ha)).trans (IsBigO.by_le two_pos.le ?_)
    filter_upwards [hd,(near_fst l a).eventually H.left.zoom.le,
      (near_fst l a).eventually H.left.zoom.hsmall] with p hp hl hh
    have hu : r (site j p).1 ≤ 1 := hl.trans hh
    have he : primary R r (site j p) = r (site j p).1^2 := (site_size (L := L) hj p).1
    rw [he,abs_of_nonneg (by positivity)]
    change _ ≤ 2*r (site j p).1^4
    nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ r (site j p).1^4 by positivity)]
  refine (ε_div' H.left.zoom ht).congr ?_ ?_ <;> filter_upwards [hd] with p hp <;>
    simp only [scan,normHeat,excess,sub_div,mul_div_cancel_left₀ _ (sq_pos_of_pos hp).ne']
end Study
end Core
end KineticCanards.Circuit
