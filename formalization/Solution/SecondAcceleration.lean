module
public import Solution.RapidWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Damping the centered time derivative at recovery order two. -/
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

namespace Accelerating
variable (H : Accelerating l K b X Y d v₀ v₁ a₀ a₁ W W₀ R)
include H


theorem balanced_left (n : ℕ) :
    Balanced l X (dotEta K b X v₀ n) (ddEta K b X v₀ a₀ n) :=
  ⟨(H.wide_hierarchy n).2.fst.restrict H.wide_size,H.close.fst.dot_zero n v₀,
    H.close.fst.dd_eta H.left.travel H.first n⟩

theorem balanced_right (n : ℕ) :
    Balanced l Y (dotEta K b Y v₁ n) (ddEta K b Y v₁ a₁ n) :=
  ⟨(H.wide_hierarchy n).2.snd.restrict H.wide_size,H.close.snd.dot_zero n v₁,
    H.close.snd.dd_eta H.right.travel H.second n⟩

theorem dd_load (n : ℕ) :
    Similar (zone l) (lift d) (ddLoad K b X v₀ n) (ddLoad K b Y v₁ n) W := by
  have h₁ := (H.eta_operator (H.eta n)).mul H.speed
  have h₂ := ((H.mix n).slope.mul H.force_rate).add ((H.dot_bound n).slope.mul H.drift)
  have h₃ := ((H.wide_derivative (n+1)).slope.left H.close.radii).trans H.left.budget
  have h₄ := ((H.wide_derivative (n-1)).coord.left
    (H.close.radii.const_mul n)).trans H.left.budget
  exact ((((h₁.sub h₂).sub h₃).add h₄).sub ((H.dot_bound n).mul ((H.eps.const_mul n).mul_const b)))

theorem dd_mass (n : ℕ) :
    Twin (zone l) (lift d) (ddMass K b X n) (ddMass K b Y n) W := by
  have hh := ((H.close.radii.const_mul n).mul ((H.wide_derivative (n-1)).eval Nice.coord)).trans
    H.left.budget
  exact hh.sub (((H.eps.const_mul n).mul_const b).mul_bdd ((H.dot_mass n).trans H.radius))

theorem ref_rate :
    Similar (zone l) (lift d)
      (fun p f => a₀ p*ref₁ K X p f+v₀ p*(v₀ p*ref₂ K X p f))
      (fun p f => a₁ p*ref₁ K Y p f+v₁ p*(v₁ p*ref₂ K Y p f)) W₀ :=
  (H.close.reference₁.mul H.acceleration).add
    (((H.close.reference₂.mul H.speed).left H.speed).trans H.square)

theorem dd_ref (n : ℕ) :
    Similar (zone l) (lift d) (ddRef K b X v₀ a₀ n) (ddRef K b Y v₁ a₁ n) W := by
  have hh := (H.close.reference₁.mul H.speed).times ((H.dot_mass n).trans H.radius)
  exact ((H.close.reference.mul (H.dd_mass n)).add hh).add
    (hh.add ((H.ref_rate.trans H.higher).times (H.mass n)))

theorem improve (n : ℕ) (hw : Weighted l X W₁) (hw' : Weighted l Y W₁)
    (hf : Similar (zone l) (lift d) (ddLoad K b X v₀ n) (ddLoad K b Y v₁ n) W₁)
    (hg : Similar (zone l) (lift d) (ddRef K b X v₀ a₀ n) (ddRef K b Y v₁ a₁ n) W₁) :
    Similar (zone l) (lift d) (dotEta K b X v₀ n) (dotEta K b Y v₁ n) W₁ :=
  ((H.balanced_left n).pair (H.balanced_right n) H.close hw hw' ((hf.sub hg).congr
    (Eventually.of_forall fun _ _ _ => dd_forcing ..)
    (Eventually.of_forall fun _ _ _ => dd_forcing ..))).1

theorem second_order :
    Similar (zone l) (lift d) (dotMix K b X 2) (dotMix K b Y 2) W := by
  have hh := H.improve 2 H.left.weighted H.right.weighted (H.dd_load 2) (H.dd_ref 2)
  have hg := (H.close.reference.mul H.dot_two).add ((H.close.reference₁.mul H.speed).times (H.mass 2))
  exact (hh.add hg).congr (Eventually.of_forall fun _ _ _ => sub_add_cancel ..)
    (Eventually.of_forall fun _ _ _ => sub_add_cancel ..)
end Accelerating
end KineticCanards.Response
