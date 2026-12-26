module
public import Solution.SignedDrain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Comparing signed damped observables under changes of physical clock. -/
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


variable {y g₀ y' g₁ : Zone ι → ℝ}

theorem Parallel.signed (H : Parallel l K b X Y d v₀ v₁ W R)
    (hx : Moving l X y g₀) (hy : Moving l Y y' g₁)
    (hx' : y =O[zone l] fun _ => (1:ℝ)) (hy' : y' =O[zone l] fun _ => (1:ℝ))
    (ha : ∀ᶠ p in zone l, 1/4 ≤ a₀ p ∧ 1/4 ≤ a₁ p)
    (ht : Twin (zone l) (lift d) a₀ a₁ (fun _ => 1))
    (hg : Twin (zone l) (lift d)
      (fun p => g₀ p+radial X p^2*a₀ p*y p)
      (fun p => g₁ p+radial Y p^2*a₁ p*y' p) (fun p => W p*lift e p)) :
    Twin (zone l) (lift d) y y' (lift e) := by
  have hu := H.left.signed hx hx' (ha.mono fun _ h => h.1) hg.fst
  have hv := H.right.signed hy hy' (ha.mono fun _ h => h.2) hg.snd
  have hw := (H.eps.mul_bdd ht)
  have hq : g₁ =O[zone l] fun p => W p*lift e p :=
    (hg.snd.sub (hw.snd.mul hv)).congr (fun _ => add_sub_cancel_right ..) (fun _ => rfl)
  have he := (hg.diff.sub (hq.mul H.close.change)).sub ((hw.diff.mul hv).congr
    (fun _ => rfl) fun _ => mul_right_comm ..)
  refine ⟨hu,hv,H.left.signed (hx.difference hy H.close.fst.pos)
    (hx'.sub hy') (ha.mono fun _ h => h.1) (d := fun i => e i*d i) ?_⟩
  exact he.congr (fun _ => by ring) fun _ => mul_assoc ..
end KineticCanards.Response
