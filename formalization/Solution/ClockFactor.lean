module
public import Solution.ClockGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The common comparison factor for the two clocks extends continuously to the endpoints. -/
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

variable {ρ : ℝ}

open Stage
variable {Z W : ι → Datum} {x y : ι → Trial}

variable {j : Stage}

theorem closed_le {f g : ℝ → ℝ} (hf : ContinuousOn f seg) (hg : ContinuousOn g seg)
    (h : ∀ x ∈ middle, f x ≤ g x) : ∀ x ∈ seg, f x ≤ g x := by
  rw [← closure_Ioo zero_ne_one] at hf hg ⊢
  exact fun _ hx => le_on_closure h hf hg hx

def inside (l : Filter ι) := across l fun _ => middle

def OnSeg (l : Filter ι) (f : ι × ℝ → ℝ) :=
  ∀ᶠ i in l, ContinuousOn (fun s => f (i,s)) seg

theorem closed_O {f g : ι × ℝ → ℝ} (hf : OnSeg l f) (hg : OnSeg l g)
    (he : f =O[inside l] g) : f =O[line l] g := by
  obtain ⟨C,hc,h⟩ := he.exists_pos
  refine isBigO_iff.mpr ⟨C,across_iff.mpr ?_⟩
  filter_upwards [hf,hg,across_iff.mp h.bound] with i hu hv hd
  exact closed_le hu.norm (continuousOn_const.mul hv.norm) hd

theorem closed_twin {f g m : ι × ℝ → ℝ} (hf : OnSeg l f) (hg : OnSeg l g) (hm : OnSeg l m)
    (he : Twin (inside l) (axes d) f g m) : Twin (line l) (axes d) f g m := by
  refine ⟨closed_O hf hm he.fst,closed_O hg hm he.snd,closed_O ?_ ?_ he.diff⟩
  · exact (hf.and hg).mono fun _ hi => hi.1.sub hi.2
  exact hm.mono fun i hi => hi.mul (continuousOn_const (c := d i))

theorem inside_coord (j : Stage) (l : Filter ι) :
    Tendsto (fun p : ι × ℝ => (p.1,j.coord p.2)) (inside l) (line l) :=
  across_map (across_fst l _) ((across_mem l _).mono fun _ hs =>
    j.coord_mem (Ioo_subset_Icc_self hs))

theorem line_coord (j : Stage) (l : Filter ι) :
    Tendsto (fun p : ι × ℝ => (p.1,j.coord p.2)) (line l) (line l) :=
  across_map (line_fst l) ((line_mem l).mono fun _ hs => j.coord_mem hs)

def model (j : Stage) (N t : ℝ) := if j.rising then Rise.size N t else Speed.weight N t
def divisor (j : Stage) (N s : ℝ) :=
  if j.rising then 1/max (1/√N) (j.root s) else √N+N*j.root s

theorem divisor_cont {N : ℝ} (j : Stage) (hp : 0 < N) : Continuous (divisor j N) := by
  have hc : Continuous j.root := continuous_iff_continuousAt.mpr fun s =>
    (j.root_deriv s).continuousAt
  unfold divisor
  split
  · exact continuous_const.div (continuous_const.max hc)
      (fun _ => ((by positivity : (0:ℝ) < 1/√N).trans_le (le_max_left _ _)).ne')
  fun_prop

theorem divisor_pos {N s : ℝ} (j : Stage) (hp : 0 < N) (hs : s ∈ seg) :
    0 < divisor j N s := by
  have ha := (j.root_mem hs).1
  unfold divisor
  split <;> positivity

theorem divisor_eq {N s : ℝ} (j : Stage) (hp : 0 < N) (hs : s ∈ seg) :
    j.root s*divisor j N s = model j N (j.coord s) := by
  have ha := (j.root_mem hs).1
  have hb := sqrt_pos.mpr hp
  unfold divisor model coord
  split
  · rw [Rise.size,Rise.shape,Real.sqrt_monotone.map_min,sqrt_one,sqrt_mul hp.le,sqrt_sq ha]
    rcases le_total (1/√N) (j.root s) with he|he
    · have hh := (one_div_pos.mpr hb).trans_le he
      rw [max_eq_right he,min_eq_left (by rw [mul_comm]; exact (div_le_iff₀ hb).mp he)]
      field_simp
    rw [max_eq_left he,min_eq_right (by rw [mul_comm]; exact (le_div_iff₀ hb).mp he)]
    field_simp
  rw [Speed.weight,sqrt_mul hp.le,sqrt_sq ha]
  ring

def vLine (P : Physical K b Rm) (j : Stage) (r : ι → ℝ) (X : ι → Leg) (p : ι × ℝ) :=
  (X p.1).velocity P j (r p.1) p.2
def modelLine (j : Stage) (R r : ι → ℝ) (p : ι × ℝ) := model j (count R r p.1) p.2

theorem Valid.piece (H : Valid l P A L ρ R r h Z x) (j : Stage) :
    ∀ᶠ i in l, (legs P Z x j i).Piece P j (r i) L (R i) (h i) := by
  cases he : j.rising
  · exact (H.down he).mono fun _ hi => ⟨rfl,by simpa only [he,Bool.false_eq_true,↓reduceIte]⟩
  exact (H.up he).mono fun _ hi => ⟨rfl,by simpa only [he,↓reduceIte]⟩

theorem Coupled.velocity (H : Coupled l P A L ρ R r h d q Z W x y) (j : Stage) :
    Twin (line l) (axes d) (vLine P j r (legs P Z x j)) (vLine P j r (legs P W y j))
      (modelLine j R r) ∧
    modelLine j R r =O[line l] vLine P j r (legs P Z x j) ∧
    modelLine j R r =O[line l] vLine P j r (legs P W y j) := by
  unfold vLine Leg.velocity Leg.sqVelocity modelLine model
  cases he : j.rising
  · have hd := H.falling he
    simpa only [Bool.false_eq_true,↓reduceIte]
      using! And.intro (hd.speed H.force H.order) (And.intro hd.fx.away hd.fy.away)
  have hu := H.rising he
  simpa only [↓reduceIte]
    using! And.intro (hu.speed H.order) hu.away

end KineticCanards.Passage
