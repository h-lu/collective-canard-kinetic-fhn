module
public import Solution.TapeStrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Paired path estimates including both differentiated weights. -/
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


theorem Compared.close (H : Compared l P A L ρ R r h d q X Y) :
    Close l K b (slices P ρ r X) (slices P ρ r Y) d := by
  refine ⟨H.left.good,H.right.good,.rfl,H.amplitude,H.mean.gap,?_⟩
  have hu := (H.times.toTwin.swap.diff).ratio H.times.left (H.left.nominal_pos.mono fun _ h => h.ne')
  refine hu.congr' ?_ ?_
  · filter_upwards [H.left.clock_pos] with p hp
    rw [Response.ratio,sub_div,div_self hp.ne']
  filter_upwards [H.left.nominal_pos] with p hp
  exact mul_div_cancel_left₀ _ hp.ne'

theorem Compared.parallel (H : Compared l P A L ρ R r h d q X Y) :
    Parallel l K b (slices P ρ r X) (slices P ρ r Y) d (speed P ρ r X) (speed P ρ r Y)
      (primary R r) R :=
  ⟨H.left.strand,H.right.strand,H.close,H.velocity.diff⟩

theorem Compared.accelerating (H : Compared l P A L ρ R r h d q X Y) :
    Accelerating l K b (slices P ρ r X) (slices P ρ r Y) d (speed P ρ r X) (speed P ρ r Y)
      (acc P ρ r X) (acc P ρ r Y) (primary R r) (secondary L R r) R :=
  ⟨H.parallel,H.left.acceleration,H.right.acceleration,H.left.size,H.left.second_size,
    H.left.small_square,H.derivative,H.left.secondary_weight,H.right.secondary_weight,
    H.left.squared_weight,H.right.squared_weight⟩

theorem Admissible.sigma_bound (H : Admissible l P A L ρ R r h X) :
    (fun i => (X i).σ) =O[l] h := IsBigO.by_abs (H.data.mono fun _ hi => (hi 0).small)
end KineticCanards.Circuit
