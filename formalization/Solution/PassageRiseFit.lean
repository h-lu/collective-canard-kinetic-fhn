module
public import Solution.PassageRiseUpdate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A two-sided update that fixes precisely the rising speed seam. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)

variable {K b Rm L A s a : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {X Y : ι → Leg}

def biasUpdate (P : Physical K b Rm) (r : ℝ) (X Y : Leg) :=
  P.planar X.σ + (X.patch P r).update (Y.patch P r) (1/2) (X.bias-P.planar X.σ)

theorem bias_fixed {r : ℝ} {X Y : Leg} (hσ : X.σ = Y.σ)
    (hx : 0 < (X.patch P r).gain (1/2)) (hy : 0 < (Y.patch P r).gain (1/2))
    (hX : Turn (X.riseA P r) (X.riseB P r) (X.rising P r))
    (hY : Turn (Y.riseA P r) (Y.riseB P r) (Y.rising P r)) :
    biasUpdate P r X Y = X.bias ↔ X.up P r 1 = Y.up P r 1 := by
  have he : X.ref P 1 = Y.ref P 1 := by simp [Leg.ref,Leg.atPos,Leg.z,hσ]
  rw [biasUpdate,← eq_sub_iff_add_eq',Seam.Patch.fixed_iff _ _ hx hy]
  change X.rising P r 1-X.ref P 1^2 = Y.rising P r 1-Y.ref P 1^2 ↔ _
  rw [he,sub_left_inj]
  exact ⟨fun hh => congrArg sqrt hh,fun hh => by
    rw [← hX.speed_sq (by simp : (1:ℝ) ∈ seg),← hY.speed_sq (by simp : (1:ℝ) ∈ seg)]
    exact congrArg (fun z => z^2) hh⟩

theorem identical_rise (S : Zoom l R r h) (hl : 4 ≤ L)
    (hx : ∀ᶠ i in l, Leg.Up P L (R i) (r i) (h i) (X i)) :
    ∀ᶠ i in l, 0 < ((X i).patch P (r i)).gain (1/2) :=
  (Rising.side S hl hx).pos

variable {V W : ι → Leg}
theorem bias_change (U : Rising l P L R r h d q X Y) (T : Rising l P L R r h d q V W)
    (hp : ∀ᶠ i in l, (X i).s = 1 ∧ (V i).s = -1)
    (he : ∀ᶠ i in l, (X i).σ = (V i).σ ∧ (X i).bias = (V i).bias ∧
      (Y i).σ = (W i).σ ∧ (Y i).bias = (W i).bias)
    (hq : q =O[l] d) (hd : d =O[l] w) (hw : q =O[l] fun i => h i*w i) (hn : ∀ᶠ i in l, 0 ≤ w i) :
    Twin l w (fun i => biasUpdate P (r i) (X i) (V i)-P.planar (X i).σ)
      (fun i => biasUpdate P (r i) (Y i) (W i)-P.planar (Y i).σ) h := by
  have enlarge {X Y : ι → Leg} (H : Rising l P L R r h d q X Y) :
      Rising l P L R r h w q X Y := ⟨H.enlarge hn hd,H.up₁,H.up₂,H.input⟩
  have hx := U.control (hp.mono fun _ hi => hi.1) hq hd hw
  have hv := T.control (hp.mono fun _ hi => hi.2) hq hd hw
  have hv' : Seam.Patch.Control l (1/2) (-1) (count R r) w (fun i => r i*h i)
      (fun i => (X i).bias-P.planar (X i).σ) (fun i => (Y i).bias-P.planar (Y i).σ)
      (fun i => (V i).patch P (r i)) (fun i => (W i).patch P (r i)) := by
    obtain ⟨F,G,hF,hG,hT⟩ := hv.loads
    refine ⟨hv.size,hv.initial,F,G,?_,?_,hT⟩
    · filter_upwards [he,hF] with i hi hf
      rw [hi.1,hi.2.1]
      exact hf
    filter_upwards [he,hG] with i hi hg
    rw [hi.2.2.1,hi.2.2.2]
    exact hg
  have hu := ((enlarge U).patch (hq.trans hd)).update
    ((enlarge T).patch (hq.trans hd)) (by norm_num) hx hv'
  have hi := hu.rhs (z := h) (U.zoom.rp.mono fun i h => mul_div_cancel_left₀ _ h.ne')
  simpa only [biasUpdate,add_sub_cancel_left] using! hi

end KineticCanards.Passage
