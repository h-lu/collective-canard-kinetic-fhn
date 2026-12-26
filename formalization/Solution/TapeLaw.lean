module
public import Solution.TimedEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The physical law, fitted parameter, and shifts by whole excursions. -/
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

variable {U V : ι → Peaks} {J I : ι → Drive}

namespace Tape
variable (Z : Tape)
def volts (P : Physical K b Rm) (ρ r : ℝ) : Signal ℝ :=
  fun m s => P.xf Z.σ+Z.height P ρ r m s
def recover (P : Physical K b Rm) (ρ r : ℝ) : Signal ℝ := fun m s =>
  let v := Z.volts P ρ r m s
  f v + Z.σ*feedbackLaw Z.σ v (Z.track P ρ r m s) - Z.speed P ρ r m s
def laws (P : Physical K b Rm) (ρ r : ℝ) : Signal Law := fun m s =>
  project (Z.track P ρ r m s) Z.σ r (Z.volts P ρ r m s) (Z.recover P ρ r m s)
def fit (P : Physical K b Rm) (ρ r : ℝ) (n : ℕ) :=
  P.planar Z.σ + ((Z.block n).pick P ρ r).2
def cell (P : Physical K b Rm) (ρ r : ℝ) (n : ℕ) :=
  Tilt.offset K b (Z.σ^2)-r^2*Z.fit P ρ r n

theorem drop_laws (P : Physical K b Rm) (ρ r : ℝ) (k m : ℕ) (s : ℝ)
    (he : (Z.drop k).track P ρ r m s = Z.track P ρ r (m+4*k) s) :
    (Z.drop k).laws P ρ r m s = Z.laws P ρ r (m+4*k) s := by
  simp only [laws,recover,volts,he,drop_height,drop_speed]
  rfl

end Tape

def actualY (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) :=
  readAt fun i => (X i).recover P ρ (r i)
def laws (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) :=
  readAt fun i => (X i).laws P ρ (r i)

theorem Given.drop_laws (H : Given l P A L ρ R r h U) (k : ι → ℕ) :
    ∀ᶠ i in l, ∀ m, ∀ t ∈ seg, (((U i).drop (k i)).run P ρ (r i)).laws P ρ (r i) m t =
      (run P ρ r U i).laws P ρ (r i) (m+4*k i) t := by
  filter_upwards [H.drop_run k,H.admissible.drop_track k] with i hi hh
  intro m t ht
  rw [hi]
  exact Tape.drop_laws _ _ _ _ _ _ _ (hh m t ht)

theorem signed_graph (hK : 128 ≤ K) (σ m : ℝ) :
    Tilt.graph K (σ^2) m = Tilt.signedGraph K (σ,m) := by
  rw [Tilt.graph,sqrt_sq_eq_abs]
  rcases le_total 0 σ with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,Tilt.signedGraph_even hK]

namespace Admissible
variable (H : Admissible l P A L ρ R r h X)
include H

theorem fold : ∀ᶠ i in l, P.xf (X i).σ = Tilt.fold K ((X i).σ^2) :=
  H.sigma_limit.eventually P.fold

theorem graph :
    ∀ᶠ p in zone l, actualY P ρ r X p =
      Tilt.graph K ((X p.1).σ^2) (stateX (slices P ρ r X) p) +
        (X p.1).σ^2*lag K b (slices P ρ r X) p-speed P ρ r X p := by
  filter_upwards [H.good.lag_eq] with p hp
  change (X p.1).σ*lag K b (slices P ρ r X) p =
    forceIn K b (slices P ρ r X) p +
      Tilt.center K ((X p.1).σ,stateX (slices P ρ r X) p) at hp
  change f (stateX (slices P ρ r X) p)+(X p.1).σ*forceIn K b (slices P ρ r X) p-
    speed P ρ r X p = _
  rw [signed_graph P.strong,Tilt.signedGraph,sq,mul_assoc,hp]
  simp only
  ring

theorem recovery :
    ∀ᶠ p in zone l, actualY P ρ r X p =
      Tilt.height K ((X p.1).σ^2)+relativeY P ρ r X p := by
  filter_upwards [H.graph,H.inside,(initial l).eventually H.fold,
    (initial l).eventually (H.sigma_limit.eventually P.correct)] with p hp hu hf hc
  have he : stateX (slices P ρ r X) p = P.xf (X p.1).σ+zed P ρ r X p := rfl
  rw [hp,he,hf,relativeY,pointAt,hc _ hu,Tilt.rise]
  ring

theorem means :
    ∀ᶠ p in zone l, x (laws P ρ r X p) = stateX (slices P ρ r X) p ∧
      y (laws P ρ r X p) = actualY P ρ r X p := by
  filter_upwards [H.good.cost,(initial l).eventually H.good.center,here l] with p hp hc ht
  exact ⟨hp.full.project_x (hc _ _ ht).1 _ _ _ _,hp.full.project_y (hc _ _ ht).2 _ _ _ _⟩

theorem glued_laws : ∀ᶠ i in l, glued ((X i).laws P ρ (r i)) := by
  filter_upwards [H.good.saturated,H.travel,H.speed_glued] with i hi hm hs
  intro m
  have hv : (X i).volts P ρ (r i) (m+1) 1 = (X i).volts P ρ (r i) m 0 := hm.1 m
  have ht : (X i).track P ρ (r i) (m+1) 1 = (X i).track P ρ (r i) m 0 := hi.glue m
  simp only [Tape.laws,Tape.recover,ht,hv,hs m]

end Admissible
end KineticCanards.Circuit
