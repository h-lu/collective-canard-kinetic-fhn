module
public import Solution.CorrectedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Moment estimates for the transformed recovery with prescribed feedback size. -/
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


open Poisson

theorem Good.dragZ (G : Good l K b X) :
    Scale (zone l) (marginal K b X) (Response.dragZ K b X) (fun _ => 1) :=
  (Scale.scalar G.voltage.full (isBigO_const_one _ _ _)).sub
    (G.voltage.regular_test (regular_grad G.params.strong regular_coord) G.env_bound)

theorem Good.dragZ_pos (G : Good l K b X) (p : Zone ι) (z : Plane) :
    1/4 ≤ Response.dragZ K b X p z :=
  G.params.coupling.1.trans (sub_le_sub_left (grad_nonpos G.params.strong (env X p) (U z)) b |>.trans' (sub_zero b).symm.le)

theorem Good.offsetZ (G : Good l K b X) :
    Scale (zone l) (marginal K b X) (fun p z => radial X p*solve K coord (env X p,U z)) (fun _ => 1) :=
  (G.voltage.regular_test (regular_solve G.params.strong regular_coord) G.env_bound).coef G.radial_bound

theorem Good.Z_local (G : Good l K b X) :
    Scale (zone l) (marginal K b X) (Z K X) (lift (fun y => (root X y)⁻¹)) := by
  refine G.V_initial.sub (G.offsetZ.trans (IsBigO.by_pos ?_))
  filter_upwards [G.radial_pos,G.radial_le] with p hp hq
  exact ⟨zero_le_one,one_le_inv₀ hp |>.mpr hq⟩

theorem Good.J (G : Good l K b X) :
    Scale (zone l) (marginal K b X) (diffusion K X) (radial X) := by
  have hm := G.voltage.regular_test (regular_grad G.params.strong regular_coord) G.env_bound
  exact (Scale.scalar hm.full ((isBigO_refl (radial X) _).const_mul_left (-√2))).times hm

theorem lift_mul {w W : Zone ι → ℝ} (hw : w =O[zone l] W) (hd : d =O[l] e) :
    (fun p => w p*lift d p) =O[zone l] (fun p => W p*lift e p) :=
  hw.mul (hd.comp_tendsto (initial l))

theorem lift_ge {w W : Zone ι → ℝ} (hw : w =O[zone l] W) (he : (fun _ => (1:ℝ)) =O[l] e) :
    w =O[zone l] (fun p => W p*lift e p) := by
  simpa only [lift,mul_one] using lift_mul hw he

theorem Strand.corrected (S : Strand l K b X v₀ W R)
    (he : (fun _ => (1:ℝ)) =O[l] e)
    (hg : lagForce K b X =O[zone l] fun p => Response.wide X W p*lift e p) :
    Corrected l X W e (marginal K b X) (Z K X) (dragZ K b X) (increment K b X v₀)
      (diffusion K X) := by
  have G := S.good
  have hK := G.params.strong
  have hu := G.voltage.regular_test (regular_grad hK regular_coord) G.env_bound
  have hv := G.voltage.regular_test (regular_solve hK regular_coord).shift G.env_bound
  have hh := G.voltage.full
  have hb := lift_ge S.speed he
  have ha := lift_ge S.root_order he
  have ht := (((Scale.scalar hh hg).times hu).sub ((Scale.scalar hh hb).times hv)).sub
    (((Scale.scalar hh ha).times G.dragZ).times G.offsetZ)
  have hm := ht.left (isBigO_refl (radial X) _)
  have hl := hm.trans (e := fun p => budgetRate X W p*lift e p)
    ((isBigO_refl ..).congr (fun _ => mul_assoc ..) fun _ => rfl)
  refine ⟨⟨_,G.Z_local⟩,?_,Eventually.of_forall G.dragZ_pos,?_,
    G.J.trans (lift_ge (isBigO_refl ..) he),G.Z_flow S.travel⟩
  · filter_upwards [hu.regular,hv.regular,G.dragZ.regular] with p hp hq hr
    exact ((((Moderate.const _).mul hr).mul probeV.basic).add
      ((Moderate.const _).mul hp)).sub ((Moderate.const _).mul hq)
  refine hl.congr (Eventually.of_forall fun p z => ?_)
  unfold Z corrector increment amended dragZ
  ring

theorem Strand.recovery_of (S : Strand l K b X v₀ W R)
    (he : (fun _ => (1:ℝ)) =O[l] e)
    (hg : lagForce K b X =O[zone l] fun p => Response.wide X W p*lift e p) :
    Scale (zone l) (marginal K b X) (fun _ => V) (lift e) :=
  (((S.corrected he hg).control S).add
    (S.good.offsetZ.trans (he.comp_tendsto (initial l)))).congr
      (Eventually.of_forall fun _ _ => sub_add_cancel ..)
end KineticCanards.Response
