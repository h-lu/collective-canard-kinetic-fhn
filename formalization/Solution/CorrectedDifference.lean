module
public import Solution.ParallelStrands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bounds for the forcing in the two-path corrected moment equation. -/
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
namespace Parallel
variable (H : Parallel l K b X Y d v₀ v₁ W R)
include H


theorem excitation
    (he : (fun p => lagForce K b X p-lagForce K b Y p) =O[zone l] fun p => wide X W p*lift d p) :
    Scale (zone l) (joint K b X Y) (fun p z => ΔI K b X Y v₀ v₁ p z+
      radial X p^2*dragZ K b X p z.1*ΔZ K X Y p z)
      (fun p => budgetRate X W p*lift d p) := by
  have C := H.close
  have hK := C.params.strong
  have hf := regular_grad hK regular_coord
  have hg := (regular_solve hK regular_coord).shift
  have h₁ := (Scale.scalar C.full he).times (C.leftU.regular_test hf C.fst.env_bound)
  have h₂ := (C.grad_gap hf).left H.right_force
  have h₃ := (Scale.scalar C.full H.speed_wide.diff).times (C.leftU.regular_test hg C.fst.env_bound)
  have h₄ := (C.grad_gap hg).left H.speed_wide.snd
  have h₅ := ((C.grad_gap hf).times (C.right_scale H.right.recovery)).left H.left.root_order
  have h₆ := ((C.left_scale C.fst.dragZ).factor C.offset_gap).left H.left.root_order
  have h₇ := H.right_increment.mul (Scale.scalar C.full C.change)
  have h₈ := (((((h₁.add h₂).sub h₃).sub h₄).add h₅).sub h₆).left (isBigO_refl (radial X) _)
  have h₉ := h₈.trans (e := fun p => budgetRate X W p*lift d p)
    ((isBigO_refl ..).congr (fun _ => mul_assoc ..) fun _ => rfl)
  refine (h₉.sub h₇).congr ?_
  filter_upwards [C.radial_eq] with p hp
  intro z
  unfold ΔI ΔZ Z corrector increment amended dragZ resistance
  rw [hp]
  ring

theorem corrected
    (he : (fun p => lagForce K b X p-lagForce K b Y p) =O[zone l] fun p => wide X W p*lift d p) :
    Corrected l X W d (joint K b X Y) (ΔZ K X Y) (fun p z => dragZ K b X p z.1)
      (ΔI K b X Y v₀ v₁) (ΔJ K X Y) := by
  have C := H.close
  refine ⟨⟨fun _ => 1,(C.left_scale H.left.Z).sub (C.right_scale H.right.Z)⟩,?_,
    Eventually.of_forall fun _ _ => C.fst.dragZ_pos _ _,H.excitation he,C.noise,
    C.Δ_flow H.left.travel H.right.travel⟩
  filter_upwards [(C.left_scale H.left.increment_size).regular,H.right_increment.regular] with p hp hq
  exact hp.sub ((Moderate.const _).mul hq)

theorem recovery_of
    (he : (fun p => lift (sigma X) p*(lag K b X p-lag K b Y p)) =O[zone l]
      fun p => wide X W p*lift d p) :
    Scale (zone l) (joint K b X Y) (fun _ z => V z.1-V z.2) (lift d) := by
  have hh := H.right_lag.mul H.close.amplitudes.gap
  have hg := (H.corrected ((he.add hh).congr (fun _ => by unfold lagForce; ring)
    fun _ => rfl)).control H.left
  exact (hg.add H.close.offset_gap).congr (Eventually.of_forall fun _ _ => by
    unfold ΔZ Z corrector; ring)
end Parallel
end KineticCanards.Response
