module
public import Solution.SelfHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Comparison of displacements by integration of a continuous majorant. -/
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


structure Gradient (F f : ℝ → ℝ) : Prop where
  cont : ContinuousOn F seg
  slope : ∀ s ∈ middle, HasDerivAt F (f s) s

variable {F G f g a : ℝ → ℝ}

theorem Gradient.sub (h : Gradient F f) (q : Gradient G g) :
    Gradient (fun s => F s-G s) (fun s => f s-g s) :=
  ⟨h.cont.sub q.cont,fun t ht => (h.slope t ht).sub (q.slope t ht)⟩

theorem Gradient.bound (h : Gradient F f) (ha : ContinuousOn a seg)
    (hh : ∀ s ∈ seg, |f s| ≤ a s) : |F 1-F 0| ≤ total a := by
  have hc := lift_cont ha
  have he : integralPath (Speed.lift a) 1 = total a := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun _ ht => Speed.lift_eq a ht
  rw [← he]
  refine abs_compare (a := 0) (b := 1) (F := fun s => F s-F 0)
    (h.cont.sub continuousOn_const) (integral_cont hc).continuousOn
    (by simp [integralPath]) ?_ (by simp)
  intro t ht i hi _
  refine ⟨_,_,(h.slope t ht).sub_const _,integral_deriv hc _,?_⟩
  rw [Speed.lift_eq a (Ioo_subset_Icc_self ht)]
  exact (le_abs_self _).trans (by rw [abs_mul,hi,one_mul]; exact hh _ (Ioo_subset_Icc_self ht))

def fluxLine (f : ι → ℝ → ℝ) (p : ι × ℝ) := f p.1 p.2
def displacement (F : ι → ℝ → ℝ) (i : ι) := F i 1-F i 0

structure Envelope (l : Filter ι) (a : ι → ℝ → ℝ) (w : ι → ℝ) : Prop where
  cont : ∀ᶠ i in l, ContinuousOn (a i) seg
  nn : ∀ᶠ i in l, ∀ s ∈ seg, 0 ≤ a i s
  size : (fun i => total (a i)) =O[l] w

variable {E D u v M N : ι → ℝ → ℝ}

theorem Envelope.mul (H : Envelope l M w) (hd : ∀ᶠ i in l, 0 ≤ d i) :
    Envelope l (fun i s => M i s*d i) (fun i => w i*d i) := by
  refine ⟨H.cont.mono fun _ h => h.mul continuousOn_const,(H.nn.and hd).mono
    fun _ h s hs => mul_nonneg (h.1 s hs) h.2,?_⟩
  simp only [total.mul']
  exact H.size.mul (isBigO_refl ..)

theorem Envelope.add (H : Envelope l M w) (G : Envelope l N w) :
    Envelope l (fun i s => M i s+N i s) w := by
  refine ⟨(H.cont.and G.cont).mono fun _ h => h.1.add h.2,(H.nn.and G.nn).mono
    fun _ h s hs => add_nonneg (h.1 s hs) (h.2 s hs),?_⟩
  exact (H.size.add G.size).congr' ((H.cont.and G.cont).mono fun _ h =>
    (total.add h.1 h.2).symm) .rfl

theorem Envelope.control (H : Envelope l M w) (hE : ∀ᶠ i in l, Gradient (E i) (u i))
    (hu : fluxLine u =O[line l] fluxLine M) : displacement E =O[l] w := by
  obtain ⟨C,hc,hb⟩ := hu.positive_bound (across_iff.mpr H.nn)
  apply IsBigO.trans _ H.size
  refine IsBigO.by_le hc.le ?_
  filter_upwards [hE,H.cont,across_iff.mp hb] with i he hh hi
  rw [← total.mul]
  exact he.bound (continuousOn_const.mul hh) hi

theorem Envelope.twin (H : Envelope l M w) (hd : ∀ᶠ i in l, 0 ≤ d i)
    (hE : ∀ᶠ i in l, Gradient (E i) (u i)) (hD : ∀ᶠ i in l, Gradient (D i) (v i))
    (hu : Twin (line l) (axes d) (fluxLine u) (fluxLine v) (fluxLine M)) :
    Twin l d (displacement E) (displacement D) w := by
  refine ⟨H.control hE hu.fst,H.control hD hu.snd,?_⟩
  have hh := (H.mul hd).control (E := fun i s => E i s-D i s) (u := fun i s => u i s-v i s)
    ((hE.and hD).mono fun _ h => h.1.sub h.2) hu.diff
  exact hh.congr' (Eventually.of_forall fun i => by simp only [displacement]; ring) .rfl

end KineticCanards.Circuit
