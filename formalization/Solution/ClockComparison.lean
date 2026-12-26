module
public import Solution.ClockFactor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two-sided estimates for elapsed time and its changes, uniform through the turns. -/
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


structure Relative (l : Filter ι) (d f g w : ι → ℝ) : Prop extends Twin l d f g w where
  left : w =O[l] f
  right : w =O[l] g

namespace Relative
variable {f g u v z : ι → ℝ} (H : Relative l d f g w)
include H

theorem mul (G : Relative l d u v z) : Relative l d
    (fun i => f i*u i) (fun i => g i*v i) (fun i => w i*z i) :=
  ⟨H.toTwin.mul G.toTwin,H.left.mul G.left,H.right.mul G.right⟩

theorem div (G : Relative l d u v z) (hn : ∀ᶠ i in l, z i ≠ 0) :
    Relative l d (fun i => f i/u i) (fun i => g i/v i) (fun i => w i/z i) :=
  ⟨H.toTwin.div G.toTwin G.left G.right hn,
    H.left.ratio G.fst ((G.left.eq_zero_imp.and hn).mono fun _ hi => mt hi.1 hi.2),
    H.right.ratio G.snd ((G.right.eq_zero_imp.and hn).mono fun _ hi => mt hi.1 hi.2)⟩

theorem reduce (G : Relative l d (fun i => u i*f i) (fun i => v i*g i)
    (fun i => z i*w i)) (hn : ∀ᶠ i in l, w i ≠ 0) : Relative l d u v z := by
  have hi := G.div H hn
  have hf := (H.left.eq_zero_imp.and hn).mono fun _ hi => mt hi.1 hi.2
  have hg := (H.right.eq_zero_imp.and hn).mono fun _ hi => mt hi.1 hi.2
  have ha : (fun i => u i*f i/f i) =ᶠ[l] u := hf.mono fun _ h => mul_div_cancel_right₀ _ h
  have hb : (fun i => v i*g i/g i) =ᶠ[l] v := hg.mono fun _ h => mul_div_cancel_right₀ _ h
  have hc : (fun i => z i*w i/w i) =ᶠ[l] z := hn.mono fun _ h => mul_div_cancel_right₀ _ h
  exact ⟨(hi.toTwin.congr ha hb).rhs hc,hi.left.congr' hc ha,hi.right.congr' hc hb⟩

theorem congr {z u v : ι → ℝ} (hf : f =ᶠ[l] u) (hg : g =ᶠ[l] v) (hw : w =ᶠ[l] z) :
    Relative l d u v z :=
  ⟨(H.toTwin.congr hf hg).rhs hw,H.left.congr' hw hf,H.right.congr' hw hg⟩

theorem comp {p : κ → ι} (hp : Tendsto p k l) :
    Relative k (fun j => d (p j)) (fun j => f (p j)) (fun j => g (p j)) (fun j => w (p j)) :=
  ⟨H.toTwin.comp hp,H.left.comp_tendsto hp,H.right.comp_tendsto hp⟩

omit H in
theorem self (f : ι → ℝ) : Relative l d f f f :=
  ⟨Twin.self _,isBigO_refl _ _,isBigO_refl _ _⟩

end Relative

def divLine (j : Stage) (R r : ι → ℝ) (p : ι × ℝ) := divisor j (count R r p.1) p.2
def clock (P : Physical K b Rm) (j : Stage) (r : ι → ℝ) (X : ι → Leg) (p : ι × ℝ) :=
  (X p.1).pace P j (r p.1) p.2

def timeScale (j : Stage) (R r : ι → ℝ) (p : ι × ℝ) :=
  2*R p.1/((r p.1)^2*divLine j R r p)

theorem Valid.clock_eq (H : Valid l P A L ρ R r h Z x) (j : Stage) :
    (fun p => 2*(legs P Z x j p.1).E*j.root p.2) =ᶠ[line l]
      fun p => clock P j r (legs P Z x j) p *
        ((r p.1)^2*vLine P j r (legs P Z x j) (p.1,j.coord p.2)) :=
  across_iff.mpr ((H.piece j).mono fun _ hi _ hs => (hi.pace_mul hs).symm)

theorem Coupled.clock (H : Coupled l P A L ρ R r h d q Z W x y) (j : Stage) :
    Relative (line l) (axes d) (Passage.clock P j r (legs P Z x j)) (Passage.clock P j r (legs P W y j))
      (timeScale j R r) := by
  have ha := H.common j
  have hu : Relative l d (coeff (legs P Z x j) Leg.E) (coeff (legs P W y j) Leg.E) R :=
    ⟨ha.endpoint,ha.scale₁,ha.scale₂⟩
  obtain ⟨hv,hx,hy⟩ := H.velocity j
  have ht : Relative (line l) (axes d) _ _ _ := ⟨hv,hx,hy⟩
  have hf := across_fst l (fun _ => middle)
  have hs := across_mem l (fun _ => middle)
  have hk : Tendsto id (inside l) (line l) := across_map hf
    (hs.mono fun _ hi => Ioo_subset_Icc_self hi)
  have hc (Z : ι → Datum) (x : ι → Trial) (T : Valid l P A L ρ R r h Z x) :
      OnSeg l (Passage.clock P j r (legs P Z x j)) := (T.piece j).mono fun _ hi => hi.continuous
  have hd : OnSeg l (timeScale j R r) := by
    filter_upwards [ha.zoom.rp,ha.zoom.np] with i hr hn
    exact (continuousOn_const (c := 2*R i)).div ((continuousOn_const (c := (r i)^2)).mul (divisor_cont j hn).continuousOn)
      (fun _ hi => mul_ne_zero (sq_pos_of_pos hr).ne' (divisor_pos j hn hi).ne')
  suffices he : Relative (inside l) (axes d) (Passage.clock P j r (legs P Z x j))
      (Passage.clock P j r (legs P W y j)) (timeScale j R r) from
    ⟨closed_twin (hc Z x H.first) (hc W y H.second) hd he.toTwin,
      closed_O hd (hc Z x H.first) he.left,closed_O hd (hc W y H.second) he.right⟩
  have hg := (Relative.self (fun p : ι × ℝ => (r p.1)^2)).mul (ht.comp (inside_coord j l))
  have hb := ((Relative.self (fun _ => 2)).mul (hu.comp hf)).mul
    (Relative.self (fun p => j.root p.2))
  apply hg.reduce
  · refine hb.congr (hk.eventually (H.first.clock_eq j)) (hk.eventually (H.second.clock_eq j)) ?_
    filter_upwards [hs,hf.eventually ha.zoom.rp,hf.eventually ha.zoom.np] with p hi hr hn
    have hh := Ioo_subset_Icc_self hi
    change 2*R p.1*j.root p.2 = 2*R p.1/((r p.1)^2*divisor j (count R r p.1) p.2)*
      ((r p.1)^2*model j (count R r p.1) (j.coord p.2))
    rw [← divisor_eq j hn hh]
    have := divisor_pos j hn hh
    field_simp
  filter_upwards [hs,hf.eventually ha.zoom.rp,hf.eventually ha.zoom.np] with p hi hr hn
  change (r p.1)^2*model j (count R r p.1) (j.coord p.2) ≠ 0
  rw [← divisor_eq j hn (Ioo_subset_Icc_self hi)]
  exact (mul_pos (sq_pos_of_pos hr) (mul_pos (j.root_pos hi)
    (divisor_pos j hn (Ioo_subset_Icc_self hi)))).ne'

end KineticCanards.Passage
