module
public import Solution.PassageFallSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Small uniform changes of the error in the equal-height relation. -/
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

def loss (P : Physical K b Rm) (r : ℝ) (X : Leg) := X.down P r 1-X.predicted P r 1
def fallScale (R r h : ι → ℝ) (i : ι) := h i*count R r i
def heightUpdate (P : Physical K b Rm) (r : ℝ) (X V : Leg) :=
  (loss P r X-loss P r V)/(P.F (X.σ,X.E)/r)^2

theorem FallWeight.loss_order (H : FallWeight l P L R r h X) (S : Zoom l R r h) :
    (fun i => loss P (r i) (X i)) =O[l] fallScale R r h := by
  have ht : (fun i => tolerance L (h i)) =O[l] h := (isBigO_refl h l).const_mul_left _
  apply by_estimate _ (((H.logs S).const_mul_left (64*L)).add ((ht.const_mul_left (8*L)).mul H.weight))
  exact H.good.mono fun _ hi => hi.equation.height_bound hi.solution hi.height (by simp)

namespace Falling
variable (H : Falling l P L R r h d q X Y)
include H

theorem height (hq : ∀ᶠ i in l, 0 ≤ q i) (hd : q =O[l] d) (hw : d =O[l] w)
    (hq' : q =O[l] fun i => h i*w i) :
    Twin l w (fun i => loss P (r i) (X i)) (fun i => loss P (r i) (Y i)) (fallScale R r h) := by
  obtain ⟨C,hc,hv⟩ := H.compare hq
  have hm := ((H.log_order C hd).trans hw).mul (H.fx.logs H.zoom)
  have hf := (H.ext_order C hd hw hq').mul H.fx.weight
  have hi := hm.add (hf.congr (fun _ => rfl) (fun i =>
    show h i*w i*count R r i = w i*(h i*count R r i) by ring))
  refine ⟨H.fx.loss_order H.zoom,H.fy.loss_order H.zoom,
    by_estimate ?_ (hi.congr (fun _ => rfl) (fun _ => mul_comm ..))⟩
  filter_upwards [hv] with i h
  obtain ⟨u,v,hv⟩ := h
  exact u.equation.height_vary _ u.solution v.solution hv u.height v.height (by simp)

theorem normal :
    let f := fun i => (P.F ((X i).σ,(X i).E)/r i)^2
    let g := fun i => (P.F ((Y i).σ,(Y i).E)/r i)^2
    Twin l d f g (count R r) ∧ count R r =O[l] f ∧ count R r =O[l] g := by
  have hp := H.voltage.pair (H.endpoint.trans H.zoom.bounded)
  have hh := hp.smooth P.vs
  obtain ⟨hx,hy⟩ := hp.smooth_away P.vs.continuous (fun z => P.v_pos _ _)
  have hf := H.endpoint.mul_bdd hh
  have hu : Twin l d (fun i => P.F ((X i).σ,(X i).E)) (fun i => P.F ((Y i).σ,(Y i).E)) R :=
    hf.congr (Eventually.of_forall fun i => P.v_eq _ _) (Eventually.of_forall fun i => P.v_eq _ _)
  have he : R =O[l] fun i => P.F ((X i).σ,(X i).E) :=
    (H.scale₁.mul hx).congr (fun _ => mul_one _) (fun i => P.v_eq _ _)
  have hv : R =O[l] fun i => P.F ((Y i).σ,(Y i).E) :=
    (H.scale₂.mul hy).congr (fun _ => mul_one _) (fun i => P.v_eq _ _)
  have hn := H.zoom.rp.mono fun _ hi => hi.ne'
  exact ⟨(hu.div (Twin.self r) (isBigO_refl _ _) (isBigO_refl _ _) hn).pow 2,
    (he.ratio (isBigO_refl _ _) hn).pow 2,(hv.ratio (isBigO_refl _ _) hn).pow 2⟩

theorem update {V W : ι → Leg} (U : Falling l P L R r h d q V W)
    (hq : ∀ᶠ i in l, 0 ≤ q i) (hd : q =O[l] d) (hw : d =O[l] w)
    (hq' : q =O[l] fun i => h i*w i) :
    Twin l w (fun i => heightUpdate P (r i) (X i) (V i))
      (fun i => heightUpdate P (r i) (Y i) (W i)) h := by
  obtain ⟨hv,hf,hg⟩ := H.normal
  have hn := H.zoom.np.mono fun _ hi => hi.ne'
  exact (((H.height hq hd hw hq').sub (U.height hq hd hw hq')).div (hv.enlarge hw) hf hg hn).rhs
    (hn.mono fun _ hi => mul_div_cancel_right₀ _ hi)

end Falling
end KineticCanards.Passage
