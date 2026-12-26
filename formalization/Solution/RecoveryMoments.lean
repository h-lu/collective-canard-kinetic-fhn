module
public import Solution.CorrectedDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform all-order recovery moments, Lipschitz dependence, and the mixed hierarchy. -/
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


theorem lag_wide : Twin (zone l) (lift d) (lag K b X) (lag K b Y) (wide X W) := by
  refine ⟨H.left.lag,H.right_lag,?_⟩
  apply H.left.wide.control (FinitePast.sub (FinitePast.of_bound H.close.fst.lag_initial)
    (FinitePast.of_bound H.close.snd.lag_initial)) H.close.fst.small
  intro e he hg
  have H' := H.enlarge he
  have hh := H'.close.all_mixed H.left.recovery H.right.recovery (H'.recovery_of hg) 1
  exact (H'.close.lag_loop H.left.travel H.right.travel H.left.wide H.weighted H'.speed_wide
    (hh.mul (H'.close.radii.trans H.left.root_order))).estimate.diff

theorem recovery : Scale (zone l) (joint K b X Y) (fun _ z => V z.1-V z.2) (lift d) :=
  H.recovery_of (H.close.fst.size.mul_const_order H.lag_wide.diff)

theorem mix (n : ℕ) : Similar (zone l) (lift d)
    (Response.mix K b X n) (Response.mix K b Y n) (fun _ => 1) :=
  H.close.all_mixed H.left.recovery H.right.recovery H.recovery n

theorem mass (n : ℕ) : Twin (zone l) (lift d)
    (Response.mass K b X n) (Response.mass K b Y n) (fun _ => 1) :=
  (H.mix n).eval (Nice.const 1)

theorem eta (n : ℕ) : Similar (zone l) (lift d)
    (Response.eta K b X n) (Response.eta K b Y n) (fun _ => 1) :=
  (H.mix n).sub (H.close.reference.mul (H.mass n))
end Parallel
end KineticCanards.Response
