module
public import Solution.InnerCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The fitted drift formula including the planar correction and crossing variance. -/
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


def difference (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (i : ι × ℕ) :=
  offset P ρ r X i-P.common (X i.1).σ (r i.1^2)-(X i.1).σ^2*P.χ (X i.1).σ*crossing P ρ r X i

theorem diff_eq (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (i : ι × ℕ) :
    target P ρ r X (retained P ρ r X) i = difference P ρ r X i := by
  rw [difference,target,retained,level]
  linarith only [P.retained (X i.1).σ (r i.1^2) (crossing P ρ r X i)]

namespace Study
variable (H : Study l P A L ρ R r h d D X Y)
include H

theorem sharp : Sources l P ρ R r d (weight r D) X Y (9/10)
    (retained P ρ r X) (retained P ρ r Y) := by
  intro j hj
  have ha : Band (9/10) := by constructor <;> norm_num
  have ht := (inner_time H.toCompared hj ha).toTwin
  have hu := (ht.mul (H.retain hj ha)).trans (width_height H.left.zoom H.dp (9/10))
  have hn : ∀ᶠ i in l, 0 ≤ weight r D i :=
    (H.left.zoom.rp.and H.dp).mono fun _ h => (mul_pos h.1 h.2).le
  have hv := (ht.mul (H.precise hj ha (H.improved hj))).trans (width_gain H.left.zoom hn (9/10))
  refine (hu.add hv).congr (Eventually.of_forall fun p => ?_)
    (Eventually.of_forall fun p => ?_) <;> ring

theorem matching : Twin (rows l) (row d)
    (difference P ρ r X) (difference P ρ r Y) (fun i => row r i*row D i) := by
  have hs : Size l r D (weight r D) := ⟨(H.left.zoom.rp.and H.dp).mono
    fun _ h => (mul_pos h.1 h.2).le,isBigO_refl ..⟩
  exact (H.match_target (by norm_num : (9/10:ℝ) ∈ Ioo (3/4:ℝ) 1) hs H.sharp).congr
    (Eventually.of_forall fun _ => diff_eq ..) (Eventually.of_forall fun _ => diff_eq ..)
end Study
end Core
end KineticCanards.Circuit
