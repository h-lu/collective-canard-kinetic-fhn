module
public import Solution.PhysicalContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Wasserstein control for the restored laws of two histories. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

section
variable {X Y : ι → ProbabilityMeasure Plane} {Z : ι → ProbabilityMeasure Duo}
variable {a b c d e g m n w : ι → ℝ}
theorem projection_estimate
    (hX : ∀ᶠ i in l, Full (X i)) (hY : ∀ᶠ i in l, Full (Y i)) (hZ : ∀ᶠ i in l, Full (Z i))
    (h₁ : ∀ᶠ i in l, MeasurePreserving Prod.fst (Z i).toMeasure (X i).toMeasure)
    (h₂ : ∀ᶠ i in l, MeasurePreserving Prod.snd (Z i).toMeasure (Y i).toMeasure)
    (hu : (fun i => mean (Z i) (fun z => (m i+a i*U z.1-(c i+b i*U z.2))^2)) =O[l]
      fun i => w i^2)
    (hv : (fun i => mean (Z i) (fun z => (n i+a i*e i*V z.1-(d i+b i*g i*V z.2))^2)) =O[l]
      fun i => w i^2) :
    (fun i => W₂ (project (X i) (a i) (e i) (m i) (n i))
      (project (Y i) (b i) (g i) (c i) (d i))) =O[l] w := by
  apply order_of_square
  refine IsBigO.trans (IsBigO.by_pos ?_) (hu.add hv)
  filter_upwards [hX,hY,hZ,h₁,h₂] with i hx hy hz hf hs
  have h := hz.w₂_square (Moderate.identity.fst.comp (frame_mod ..))
    (Moderate.identity.snd.comp (frame_mod ..))
    (hx.project_map hf (a i) (e i) (m i) (n i)) (hy.project_map hs (b i) (g i) (c i) (d i))
  exact ⟨sq_nonneg _,by simpa only [frame_zero,frame_one] using h⟩
end

def restored (K b : ℝ) (X : ι → Slice) (y : Zone ι → ℝ) (p : Zone ι) :=
  project (marginal K b X p) (lift (sigma X) p) (lift (root X) p) (stateX X p) (y p)

variable {X Y : ι → Slice} {d : ι → ℝ} {m n : Zone ι → ℝ}
theorem Close.restored (H : Close l K b X Y d) (hy : (fun p => m p-n p) =O[zone l] lift d) :
    (fun p => W₂ (Response.restored K b X m p) (Response.restored K b Y n p)) =O[zone l] lift d := by
  have hd := Scale.scalar H.full H.amplitudes.gap
  have hu := ((Scale.scalar H.full H.near).add (H.voltage.coef H.fst.size)).add (hd.times H.rightU)
  have hv := ((Scale.scalar H.full hy).add ((H.recovery.mul_const 8).coef H.fst.size)).add
    (hd.times H.rightV)
  unfold Response.restored
  refine projection_estimate (H.fst.cost.mono fun _ h => h.full)
    (H.snd.cost.mono fun _ h => h.full) H.full H.first H.second ?_ ?_
  · refine hu.sq.congr' (Eventually.of_forall fun p => mean_congr _ fun z => ?_) .rfl
    rw [gapU_apply]; ring
  refine hv.sq.congr' ?_ .rfl
  filter_upwards [(initial l).eventually H.same] with p hp
  apply mean_congr
  intro z
  rw [gapV_apply,show lift (root X) p = lift (root Y) p from hp]
  ring

end KineticCanards.Response
