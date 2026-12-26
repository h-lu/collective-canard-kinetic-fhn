module
public import Solution.InnerOrders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Common widths on both sides, including the scale at the smallest permitted diffusion. -/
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


def weight (r w : ι → ℝ) (i : ι) := r i*w i
def bands (R r w : ι → ℝ) := Seam.width (N R r) (row (weight r w))

theorem width_gain (S : Zoom l R r h) (hw : ∀ᶠ i in l, 0 ≤ w i) (a : ℝ) :
    (fun p => base R p*base w p) =O[near l a] bands R r w := by
  apply IsBigO.by_pos
  filter_upwards [(near_fst l a).eventually S.nonneg,(near_fst l a).eventually hw,
    (near_fst l a).eventually S.rnn,(near_fst l a).eventually S.scale,drag_pos S a] with p hr hh hn he hd
  refine ⟨mul_nonneg hr hh,?_⟩
  change R (origin p)*w (origin p) ≤ r (origin p)*w (origin p)*
    (√(count R r (origin p))+dragSize R r p)
  linarith only [congrArg (· * w (origin p)) he,mul_nonneg (mul_nonneg hn hh) hd.le]

theorem width_damp (S : Zoom l R r h) (hw : ∀ᶠ i in l, 0 ≤ w i) (a : ℝ) :
    (fun p => dragSize R r p*base (weight r w) p) =O[near l a] bands R r w := by
  apply IsBigO.by_pos
  filter_upwards [(near_fst l a).eventually hw,(near_fst l a).eventually S.rnn,
    drag_pos S a] with p hh hn hd
  have hm : 0 ≤ base (weight r w) p := mul_nonneg hn hh
  refine ⟨mul_nonneg hd.le hm,?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sqrt_nonneg _)) hm

theorem width_height (S : Zoom l R r h) (hd : ∀ᶠ i in l, 0 < D i) (a : ℝ) :
    (fun p => base R p*(base D p*height R p)) =O[near l a] bands R r (weight r D) := by
  refine IsBigO.trans (g := fun p => dragSize R r p*base (weight r (weight r D)) p) ?_
    (width_damp S ((S.rp.and hd).mono fun _ h => (mul_pos h.1 h.2).le) a)
  refine (isBigO_refl (fun p => dragSize R r p*base (weight r (weight r D)) p) _).congr' ?_ .rfl
  · filter_upwards [(near_fst l a).eventually S.rp] with p hp
    simp only [base,weight,height,dragSize,Seam.friction,drag,count,row,span,origin] at *
    field_simp

def sourceBound (l : Filter ι) (P : Physical K b Rm) (ρ : ℝ) (R r d w : ι → ℝ)
    (X Y : ι → Tape) (j : Stage) (a : ℝ) (U V : ι × ℕ → ℝ) :=
  Twin (near l a) (base d)
    (fun p => scan j (unit P ρ r X) p*(scan j (current P ρ r X) p+U p.1))
    (fun p => scan j (unit P ρ r Y) p*(scan j (current P ρ r Y) p+V p.1)) (bands R r w)

structure Size (l : Filter ι) (r D w : ι → ℝ) : Prop where
  nn : ∀ᶠ i in l, 0 ≤ w i
  lower : weight r D =O[l] w

theorem Size.boundary (S : Size l r D w) :
    (fun i => ε r i*D i) =O[l] weight r w :=
  ((isBigO_refl r l).mul S.lower).congr' (Eventually.of_forall fun i => by
    simp only [weight,ε]; ring) .rfl

namespace Study
variable (H : Study l P A L ρ R r h d D X Y)
include H

theorem load_bound (hj : j.rising = true) (ha : Band a) (hs : Size l r D w)
    {U V : ι × ℕ → ℝ} (hb : sourceBound l P ρ R r d w X Y j a U V) :
    Twin (near l a) (base d) (values (force P ρ r X j U)) (values (force P ρ r Y j V))
      (bands R r w) := by
  have hu := (H.nuisance hj ha).trans (bO hs.boundary a)
  have hd := (((damping H.toCompared hj ha).toTwin).mul hu).trans
    (width_damp H.left.zoom hs.nn a)
  refine ((Twin.const (-j.sign) |>.times hb).sub hd).congr
    (Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_) <;>
    simp only [force,Seam.values,scan,mul_assoc]

theorem source_coarse (hj : j.rising = true) (ha : Band a) (hs : Size l r D w) (hu : D =O[l] w)
    (hm : Estimate l d j a (misses P ρ r X) (misses P ρ r Y) (base w)) :
    sourceBound l P ρ R r d w X Y j a 0 0 := by
  have hh := ((inner_time H.toCompared hj ha).toTwin.mul (H.coarse hj ha hu hm)).trans
    (width_gain H.left.zoom hs.nn a)
  simpa only [sourceBound,Pi.zero_apply,add_zero] using! hh

end Study
end Core
end KineticCanards.Circuit
