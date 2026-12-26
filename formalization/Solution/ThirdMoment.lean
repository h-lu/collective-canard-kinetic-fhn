module
public import Solution.SecondResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Damping the third moment and removing its contribution to the second-order error. -/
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

open Poisson
variable {F₀ G₀ : TestFn}


def thirdDamping (K b : ℝ) (X : ι → Slice) (p : Zone ι) :=
  3*(b+variance K (env X p))

theorem Good.third_balance (G : Good l K b X) :
    ∀ᶠ p in zone l, 3*radial X p*secondResidual K b X coord p =
      dotMass K b X 3 p+radial X p^2*thirdDamping K b X p*mass K b X 3 p := by
  filter_upwards [G.dot_mass 3] with p hp
  rw [hp,secondResidual,eta_eq,M_coord G.params.strong,coord_mean G.params.strong]
  unfold evaluate coord thirdDamping radial
  simp only [show (id : ℝ → ℝ) = (fun u => u) from rfl,show (3:ℕ)-1 = 2 from rfl]
  push_cast; ring

namespace Accelerating
variable (H : Accelerating l K b X Y d v₀ v₁ a₀ a₁ W W₀ R)
include H

theorem third_moment :
    Twin (zone l) (lift d) (mass K b X 3) (mass K b Y 3) (radial X) := by
  have hK := H.close.params.strong
  have hb := H.close.params.coupling.1
  have ht : Twin (zone l) (lift d) (thirdDamping K b X) (thirdDamping K b Y) (fun _ => 1) :=
    ((Twin.const b).add (H.close.env.smooth (var_smooth hK))).const_mul 3
  refine H.toParallel.signed (H.close.fst.mass_derivative 3) (H.close.snd.mass_derivative 3)
    (H.mass 3).fst (H.mass 3).snd (e := root X) ?_ ht ?_
  · exact Eventually.of_forall fun p => by
      unfold thirdDamping
      constructor <;> linarith [variance_pos hK (env X p),variance_pos hK (env Y p)]
  have hh := ((H.close.radii.const_mul 3).mul (H.residual regular_coord)).congr
    H.close.fst.third_balance H.close.snd.third_balance
  exact hh.rhs (Eventually.of_forall fun _ => mul_comm ..)

theorem second_moment (hf : Regular F₀) :
    Twin (zone l) (lift d) (evaluate X (eta K b X 2) F₀)
      (evaluate Y (eta K b Y 2) F₀) W := by
  have ht := H.third_moment.mul_bdd (H.close.env.smooth (M_smooth H.close.params.strong hf))
  have hu := (H.close.radii.mul ht).trans (by simpa only [sq] using H.left.r_square)
  exact ((H.residual hf).add hu).congr (Eventually.of_forall fun _ => sub_add_cancel ..)
    (Eventually.of_forall fun _ => sub_add_cancel ..)
end Accelerating
end KineticCanards.Response
