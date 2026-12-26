module
public import Solution.CorrectedBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Closing the scalar feedback and all recovery moments without a priori uniform second moments. -/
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


theorem Strand.lag (S : Strand l K b X v₀ W R) :
    Response.lag K b X =O[zone l] Response.wide X W := by
  have G := S.good
  suffices h : Response.lag K b X =O[zone l] fun p => Response.wide X W p*lift (fun _ => 1) p by
    simpa [lift] using h
  apply S.wide.control (FinitePast.of_bound G.lag_initial) G.small
  intro e he hd
  have hv := S.recovery_of he hd
  have hm := G.mix_one (d := e) hv.sq
  have hp : ∀ᶠ i in l, 0 < |e i| := by
    obtain ⟨C,_,hh⟩ := he.exists_pos
    filter_upwards [hh.bound] with i hi
    by_contra! h
    have hz := le_antisymm h (abs_nonneg _)
    norm_num [Real.norm_eq_abs,hz] at hi
  have he₁ : e =O[l] (fun i => |e i|) := IsBigO.by_abs (Eventually.of_forall fun _ => le_rfl)
  have he₂ : (fun i => |e i|) =O[l] e := (isBigO_refl e l).norm_left
  exact (G.lag_loop S.travel (S.wide.scale hp) (lift_ge S.speed (he.trans he₁))
    ((hm.left S.root_order).trans (lift_mul (isBigO_refl ..) he₁))).estimate.trans
      (lift_mul (isBigO_refl ..) he₂)

theorem Strand.force (S : Strand l K b X v₀ W R) :
    lagForce K b X =O[zone l] Response.wide X W :=
  S.good.size.mul_const_order S.lag

theorem Strand.recovery (S : Strand l K b X v₀ W R) :
    Scale (zone l) (marginal K b X) (fun _ => V) (fun _ => 1) :=
  S.recovery_of (e := fun _ => 1) (isBigO_refl ..) (by simpa [lift] using S.force)

theorem Strand.mix (S : Strand l K b X v₀ W R) (n : ℕ) :
    OnTests (zone l) (Response.mix K b X n) (fun _ => 1) :=
  S.good.voltage.mixed_test (S.recovery.bpow n)

theorem Strand.Z (S : Strand l K b X v₀ W R) :
    Scale (zone l) (marginal K b X) (Response.Z K X) (fun _ => 1) :=
  S.recovery.sub S.good.offsetZ
end KineticCanards.Response
