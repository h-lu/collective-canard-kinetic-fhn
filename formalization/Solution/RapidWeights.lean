module
public import Solution.MomentAcceleration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two differentiated weights and the derivative of the voltage generator. -/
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


theorem Close.grad_generator (H : Close l K b X Y d) (h : Similar (zone l) (lift d) M N W)
    (hu : ∀ᶠ p in zone l, Acts (M p)) (hv : ∀ᶠ p in zone l, Acts (N p)) :
    Similar (zone l) (lift d) (L₁ K X M) (L₁ K Y N) W := by
  let a (X : ι → Slice) (p : Zone ι) := fun u => Poisson.shiftDir (Poisson.A K) (Response.env X p,u)
  have hf := (Poisson.regular_A H.params.strong).shift
  have hx := inBox_regular hf H.fst.env_bound
  have hy := inBox_regular hf H.snd.env_bound
  have hg := h.snd.generator_change hv
    (Eventually.of_forall fun _ => ⟨nice_regular hf _,nice_regular hf _⟩) (regular_change hf H.env)
  have ht : Similar (zone l) (lift d) (fun p f => M p (oper (a X p) f))
      (fun p f => N p (oper (a Y p) f)) W :=
    ⟨h.fst.oper hx,h.snd.oper hy,((h.diff.oper hx).add hg).congr
      (Eventually.of_forall fun _ _ _ => by unfold a; ring)⟩
  refine (ht.sub h.slope.slope).congr ?_ ?_
  · filter_upwards [hu] with p hp
    intro f hf'
    exact sub_eq_iff_eq_add.mpr ((hp.add hf'.slope.slope
      ((nice_regular hf _).mul hf'.slope)).trans (add_comm ..))
  filter_upwards [hv] with p hp
  intro f hf'
  exact sub_eq_iff_eq_add.mpr ((hp.add hf'.slope.slope
    ((nice_regular hf _).mul hf'.slope)).trans (add_comm ..))

def blend (X : ι → Slice) (W : Zone ι → ℝ) (p : Zone ι) := W p*wide X W p

structure Accelerating (l : Filter ι) (K b : ℝ) (X Y : ι → Slice) (d : ι → ℝ)
    (v₀ v₁ a₀ a₁ W W₀ : Zone ι → ℝ) (R : ι → ℝ) : Prop extends Parallel l K b X Y d v₀ v₁ W R where
  first : Moving l X v₀ a₀
  second : Moving l Y v₁ a₁
  bounded : W =O[zone l] fun _ => (1:ℝ)
  higher : W₀ =O[zone l] W
  square : (fun p => W p*W p) =O[zone l] W₀
  acceleration : Twin (zone l) (lift d) a₀ a₁ W₀
  smallX : Weighted l X W₀
  smallY : Weighted l Y W₀
  powerX : Weighted l X (fun p => W p*W p)
  powerY : Weighted l Y (fun p => W p*W p)

namespace Accelerating
variable (H : Accelerating l K b X Y d v₀ v₁ a₀ a₁ W W₀ R)
include H

theorem wide_size : wide X W =O[zone l] fun _ => (1:ℝ) :=
  H.close.fst.radial_bound.add H.bounded

theorem radius : radial X =O[zone l] fun _ => (1:ℝ) := H.close.fst.radial_bound

theorem blendX : Weighted l X (blend X W) := by
  have hh := (H.left.weighted.scale H.close.fst.positive).sum H.powerX
  simpa only [show blend X W = (fun p => W p*lift (root X) p+W p*W p) from
    funext fun _ => mul_add ..] using! hh

theorem blendY : Weighted l Y (blend X W) := by
  have hh := (H.right.weighted.scale H.close.fst.positive).sum H.powerY
  simpa only [show blend X W = (fun p => W p*lift (root X) p+W p*W p) from
    funext fun _ => mul_add ..] using! hh

theorem to_blend : (fun p => radial X p*W p) =O[zone l] blend X W :=
  (H.left.root_order.mul (isBigO_refl W _)).congr (fun _ => rfl) fun _ => mul_comm ..

theorem to_small : (fun p => radial X p*blend X W p) =O[zone l] W₀ :=
  (((isBigO_refl W _).mul H.left.budget).congr
    (fun _ => mul_left_comm ..) fun _ => rfl).trans H.square

theorem eta_operator {n : ℕ}
    (he : Similar (zone l) (lift d) (eta K b X n) (eta K b Y n) W₁) :
    Similar (zone l) (lift d) (L₁ K X (eta K b X n)) (L₁ K Y (eta K b Y n)) W₁ :=
  H.close.grad_generator he ((H.close.fst.eta_mass n).mono fun _ h => h.toActs)
    ((H.close.snd.eta_mass n).mono fun _ h => h.toActs)

theorem preliminary :
    Twin (zone l) (lift d) (dotLag K b X v₀) (dotLag K b Y v₁) W := by
  have hh := H.toParallel.loop.bounds.2.regular
    ((H.close.snd.dot_zero 0 v₁).mono fun _ h => h.toActs) Poisson.regular_H H.close.env
  exact hh.add (H.speed.mul_bdd (H.close.zeroth.regular
    ((H.close.snd.eta_mass 0).mono fun _ h => h.toActs) Poisson.regular_H.shift H.close.env))

theorem force_rate : Twin (zone l) (lift d) (dotForce K b X v₀) (dotForce K b Y v₁) W :=
  H.close.amplitudes.times H.preliminary

theorem dot_bound (n : ℕ) : Similar (zone l) (lift d) (dotMix K b X n) (dotMix K b Y n)
    (fun _ => 1) := (H.toParallel.wide_derivative n).trans H.wide_size

end Accelerating
end KineticCanards.Response
