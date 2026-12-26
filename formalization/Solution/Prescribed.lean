module
public import Solution.DriveOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Prescribed maxima and a joint estimate for changes of maxima, noise, and input forcing. -/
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


structure Peaks where
  σ : ℝ
  top : ℕ → ℝ

def Peaks.withDrive (U : Peaks) (J : Drive) : Tape := ⟨U.σ,U.top,J⟩
def Peaks.apply (U : Peaks) (P : Physical K b Rm) (ρ r : ℝ) (J : Drive) :=
  (U.withDrive J).push P ρ r
def Peaks.input (U : Peaks) (P : Physical K b Rm) (ρ r : ℝ) :=
  canonical (U.apply P ρ r)
def Peaks.run (U : Peaks) (P : Physical K b Rm) (ρ r : ℝ) :=
  U.withDrive (U.input P ρ r)
def Peaks.drop (U : Peaks) (k : ℕ) : Peaks := ⟨U.σ,fun n => U.top (n+k)⟩

structure Allowed (Rm R h : ℝ) (U : Peaks) : Prop where
  small : |U.σ| ≤ h
  peaks : ∀ n, Within Rm R (U.top n)

structure Gap (R d : ℝ) (U V : Peaks) : Prop where
  nn : 0 ≤ d
  sigma : |U.σ-V.σ| ≤ d
  peaks : ∀ n, |U.top n-V.top n| ≤ R*d

theorem Gap.refl {R d : ℝ} (U : Peaks) (hr : 0 ≤ R) (hd : 0 ≤ d) : Gap R d U U :=
  ⟨hd,by simpa,fun _ => by simpa using mul_nonneg hr hd⟩

def attach (U : ι → Peaks) (J : ι → Drive) (i : ι) := (U i).withDrive (J i)
def run (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (U : ι → Peaks) :=
  fun i => (U i).run P ρ (r i)

structure Given (l : Filter ι) (P : Physical K b Rm) (A L ρ : ℝ) (R r h : ι → ℝ)
    (U : ι → Peaks) : Prop where
  room : Room P A L ρ
  zoom : Zoom l R r h
  data : ∀ᶠ i in l, Allowed Rm (R i) (h i) (U i)

variable {U V : ι → Peaks} {J I : ι → Drive}

theorem Given.comp (H : Given l P A L ρ R r h U) {p : κ → ι} (hp : Tendsto p k l) :
    Given k P A L ρ (R ∘ p) (r ∘ p) (h ∘ p) (U ∘ p) :=
  ⟨H.room,H.zoom.comp hp,hp.eventually H.data⟩

theorem Given.gauge (H : Given l P A L ρ R r h U) : ∀ᶠ i in l, Gauge L (R i) (r i) :=
  ((H.zoom.scales H.room.large).and H.zoom.radius).mono fun _ h => gauge_scales h.1 h.2.1.2

theorem Given.attached (H : Given l P A L ρ R r h U)
    (hJ : ∀ᶠ i in l, Ball L (R i) (r i) (h i) (J i)) :
    Admissible l P A L ρ R r h (attach U J) := by
  refine ⟨H.room,H.zoom,?_⟩
  filter_upwards [H.data,hJ] with i hi hj
  exact fun n => ⟨hi.small,hi.peaks _,hi.peaks _,hj.cont n,hj.size n⟩

theorem Given.compare (H : Given l P A L ρ R r h U) (G : Given l P A L ρ R r h V)
    (hJ : ∀ᶠ i in l, Ball L (R i) (r i) (h i) (J i))
    (hI : ∀ᶠ i in l, Ball L (R i) (r i) (h i) (I i))
    (hg : ∀ᶠ i in l, Gap (R i) (d i) (U i) (V i))
    (ha : ∀ᶠ i in l, Apart L (R i) (r i) (d i) (J i) (I i)) :
    Compared l P A L ρ R r h d d (attach U J) (attach V I) := by
  have hn : ∀ᶠ p in rows l, 0 ≤ row d p := (rows_fst l).eventually (hg.mono fun _ h => h.nn)
  refine ⟨H.attached hJ,G.attached hI,hn,hn,isBigO_refl ..,IsBigO.by_abs ?_,IsBigO.by_abs ?_,
    IsBigO.by_abs ?_,fun j => IsBigO.by_abs ?_⟩
  · exact (rows_fst l).eventually hg |>.mono fun _ h => h.sigma
  · exact (rows_fst l).eventually hg |>.mono fun _ h => h.peaks _
  · exact (rows_fst l).eventually hg |>.mono fun _ h => h.peaks _
  apply across_iff.mpr
  filter_upwards [(rows_fst l).eventually ha] with p hp
  intro t ht
  rw [mul_comm]
  exact hp _ j _ ht

theorem Compared.half (H : Compared l P A L ρ R r h d q X Y) (hd : ∀ᶠ i in l, 0 ≤ d i) :
    ∀ᶠ i in l, Apart L (R i) (r i) (d i/2) ((X i).push P ρ (r i)) ((Y i).push P ρ (r i)) := by
  have hh := absorb_order H.shrink (H.left.zoom.limit.comp (mark_fst l))
    (((mark_fst l).eventually hd |>.and H.left.weight_pos).mono fun _ hp => mul_nonneg hp.1 hp.2.le)
  filter_upwards [marks_iff.mp hh] with i hi
  intro n j t ht
  rw [div_mul_eq_mul_div]
  exact hi n j t ht
end KineticCanards.Circuit
