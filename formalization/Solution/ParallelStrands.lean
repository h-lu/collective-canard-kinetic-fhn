module
public import Solution.RecoveryBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform bounds for synchronized paths with the same time scales. -/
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


structure Parallel (l : Filter ι) (K b : ℝ) (X Y : ι → Slice) (d : ι → ℝ)
    (v₀ v₁ W : Zone ι → ℝ) (R : ι → ℝ) : Prop where
  left : Strand l K b X v₀ W R
  right : Strand l K b Y v₁ W R
  close : Close l K b X Y d
  rate : (fun p => v₀ p-v₁ p) =O[zone l] fun p => W p*lift d p

open Poisson
namespace Close
variable (H : Close l K b X Y d)
include H

theorem radial_eq : radial X =ᶠ[zone l] radial Y := (initial l).eventually H.same

theorem grad_gap {F₀ : TestFn} (hf : Regular F₀) :
    Scale (zone l) (joint K b X Y) (fun p z =>
      F₀ (Response.env X p,U z.1)-F₀ (Response.env Y p,U z.2)) (lift d) :=
  H.leftU.regular_diff H.rightU H.voltage hf H.env

theorem offset_gap :
    Scale (zone l) (joint K b X Y) (fun p z => radial X p*solve K coord (Response.env X p,U z.1)-
      radial Y p*solve K coord (Response.env Y p,U z.2)) (lift d) := by
  refine ((H.grad_gap (regular_solve H.params.strong regular_coord)).coef H.fst.radial_bound).congr ?_
  filter_upwards [H.radial_eq] with p hp
  intro z
  rw [mul_sub,hp]

theorem noise :
    Scale (zone l) (joint K b X Y) (ΔJ K X Y) (fun p => radial X p*lift d p) := by
  have hf := regular_grad H.params.strong regular_coord
  have hd := (H.grad_gap hf).const_mul (-√2)
  have hg := (Scale.scalar H.full H.noise_change).times (H.rightU.regular_test hf H.snd.env_bound)
  refine ((hd.sub hg).left (isBigO_refl (radial X) _)).congr ?_
  filter_upwards [H.radial_eq] with p hp
  intro z
  unfold ΔJ diffusion amplitude
  rw [hp]; ring

theorem left_scale {f : Zone ι → Plane → ℝ} {w : Zone ι → ℝ}
    (hf : Scale (zone l) (marginal K b X) f w) :
    Scale (zone l) (joint K b X Y) (fun p z => f p z.1) w :=
  hf.back H.full (Probe.linear_bound fstL) H.first
theorem right_scale {f : Zone ι → Plane → ℝ} {w : Zone ι → ℝ}
    (hf : Scale (zone l) (marginal K b Y) f w) :
    Scale (zone l) (joint K b X Y) (fun p z => f p z.2) w :=
  hf.back H.full (Probe.linear_bound sndL) H.second

end Close

theorem Strand.increment_size (S : Strand l K b X v₀ W R) :
    Scale (zone l) (marginal K b X) (increment K b X v₀) (budgetRate X W) := by
  have G := S.good
  have hg := G.voltage.regular_test (regular_grad G.params.strong regular_coord) G.env_bound
  have hh := G.voltage.regular_test (regular_solve G.params.strong regular_coord).shift G.env_bound
  have hi := ((Scale.scalar hg.full S.root_order).times G.dragZ).times S.recovery
  refine (((hi.neg.add ((Scale.scalar hg.full S.force).times hg)).sub
    ((Scale.scalar hh.full S.speed).times hh)).left (isBigO_refl (radial X) _)).congr ?_
  exact Eventually.of_forall fun _ _ => by unfold increment amended dragZ; ring

namespace Parallel
variable (H : Parallel l K b X Y d v₀ v₁ W R)
include H

theorem enlarge (he : d =O[l] e) : Parallel l K b X Y e v₀ v₁ W R :=
  ⟨H.left,H.right,H.close.enlarge he,H.rate.trans (lift_mul (isBigO_refl ..) he)⟩

theorem width : Response.wide X W =ᶠ[zone l] Response.wide Y W :=
  H.close.radial_eq.mono fun _ h => congrArg (· + _) h

theorem weighted : Weighted l Y (Response.wide X W) := by
  filter_upwards [H.right.wide,H.close.same] with y hy he
  have ht : series (Response.wide X W) y = series (Response.wide Y W) y := by
    funext i t; simp only [series,Response.wide,radial,lift,he]
  rw [ht]; exact hy

theorem speed : Twin (zone l) (lift d) v₀ v₁ W :=
  ⟨H.left.rate,H.right.rate,H.rate⟩

theorem speed_wide : Twin (zone l) (lift d) v₀ v₁ (Response.wide X W) :=
  H.speed.trans (IsBigO.by_pos ((H.left.weighted.pos.and H.close.fst.radial_pos).mono fun _ h =>
    ⟨h.1.le,le_add_of_nonneg_left h.2.le⟩))

theorem right_lag : lag K b Y =O[zone l] Response.wide X W :=
  H.right.lag.congr' .rfl H.width.symm

theorem right_force : lagForce K b Y =O[zone l] Response.wide X W :=
  H.right.force.congr' .rfl H.width.symm

theorem right_increment : Scale (zone l) (joint K b X Y) (fun p z => increment K b Y v₁ p z.2)
    (budgetRate X W) :=
  (H.close.right_scale H.right.increment_size).trans
    ((isBigO_refl ..).congr' .rfl ((H.close.radial_eq.and H.width).mono
      fun _ h => congrArg₂ (· * ·) h.1.symm h.2.symm))

end Parallel
end KineticCanards.Response
