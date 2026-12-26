module
public import Solution.PassageWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Shared comparison data, allowing the diffusivities and geometric endpoints to change. -/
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

def axes (d : ι → ℝ) (p : ι × ℝ) := d p.1
def atLine {E : Type*} (X : ι → Leg) (F : Leg → ℝ → E) (p : ι × ℝ) := F (X p.1) p.2
def coeff {E : Type*} (X : ι → Leg) (F : Leg → E) (i : ι) := F (X i)

theorem line_mem (l : Filter ι) : ∀ᶠ p in line l, p.2 ∈ seg := across_mem l _
theorem line_fst (l : Filter ι) : Tendsto Prod.fst (line l) l := across_fst l _
theorem line_at (l : Filter ι) {t : ℝ} (ht : t ∈ seg) :
    Tendsto (fun i => (i,t)) l (line l) := across_at (Eventually.of_forall fun _ => ht)

structure Common (l : Filter ι) (P : Physical K b Rm) (L : ℝ) (R r h d : ι → ℝ) (X Y : ι → Leg) :
    Prop where
  zoom : Zoom l R r h
  large : 4 ≤ L
  first : ∀ᶠ i in l, Leg.Range P L (R i) (r i) (h i) (X i)
  second : ∀ᶠ i in l, Leg.Range P L (R i) (r i) (h i) (Y i)
  step : ∀ᶠ i in l, 0 ≤ d i
  voltage : Twin l d (coeff X Leg.σ) (coeff Y Leg.σ) (fun _ => 1)
  endpoint : Twin l d (coeff X Leg.E) (coeff Y Leg.E) R
  sign : ∀ᶠ i in l, (X i).s = (Y i).s
  bias : Twin l d (coeff X Leg.bias) (coeff Y Leg.bias) (fun _ => 1)

def upWeight (L : ℝ) (R r : ι → ℝ) (p : ι × ℝ) :=
  Leg.upLoad L (R p.1) (count R r p.1) p.2
def downWeight (R r : ι → ℝ) (p : ι × ℝ) :=
  Leg.downLoad (R p.1) (count R r p.1) p.2

structure Rising (l : Filter ι) (P : Physical K b Rm) (L : ℝ)
    (R r h d q : ι → ℝ) (X Y : ι → Leg) : Prop extends Common l P L R r h d X Y where
  up₁ : ∀ᶠ i in l, Leg.Up P L (R i) (r i) (h i) (X i)
  up₂ : ∀ᶠ i in l, Leg.Up P L (R i) (r i) (h i) (Y i)
  input : (fun p => atLine X Leg.J p-atLine Y Leg.J p) =O[line l] fun p => upWeight L R r p*q p.1

structure Falling (l : Filter ι) (P : Physical K b Rm) (L : ℝ)
    (R r h d q : ι → ℝ) (X Y : ι → Leg) : Prop extends Common l P L R r h d X Y where
  down₁ : ∀ᶠ i in l, Leg.Down P L (R i) (r i) (h i) (X i)
  down₂ : ∀ᶠ i in l, Leg.Down P L (R i) (r i) (h i) (Y i)
  rate : ∀ᶠ i in l, (X i).n (r i) ≤ L*(Y i).n (r i) ∧ (Y i).n (r i) ≤ L*(X i).n (r i)
  input : (fun p => atLine X Leg.J p-atLine Y Leg.J p) =O[line l] fun p => downWeight R r p*q p.1

namespace Common
variable (H : Common l P L R r h d X Y)
include H

theorem lp : 0 < L := by linarith [H.large]

theorem enlarge (hq : ∀ᶠ i in l, 0 ≤ q i) (hd : d =O[l] q) : Common l P L R r h q X Y :=
  ⟨H.zoom,H.large,H.first,H.second,hq,H.voltage.enlarge hd,H.endpoint.enlarge hd,
    H.sign,H.bias.enlarge hd⟩

theorem angle : Twin l d (coeff X Leg.s) (coeff Y Leg.s) (fun _ => 1) := by
  have hx : coeff X Leg.s =O[l] fun _ => (1:ℝ) :=
    IsBigO.by_const (C := 1) (H.first.mono fun _ hi => hi.angle.le)
  exact (Twin.same hx).congr .rfl H.sign

theorem relative : Twin l d (fun i => (X i).E/R i) (fun i => (Y i).E/R i) (fun _ => 1) := by
  have hn := H.zoom.pos.mono fun _ hi => hi.ne'
  exact (H.endpoint.div (Twin.self R) (isBigO_refl _ _) (isBigO_refl _ _) hn).rhs
    (hn.mono fun _ hi => div_self hi)

theorem scale₁ : R =O[l] coeff X Leg.E := IsBigO.by_le H.lp.le
  (H.first.mono fun _ hi => (abs_of_pos hi.pos).trans_le hi.le)

theorem scale₂ : R =O[l] coeff Y Leg.E := IsBigO.by_le H.lp.le
  (H.second.mono fun _ hi => (abs_of_pos hi.pos).trans_le hi.le)

theorem span : Twin l d (fun i => (X i).n (r i)) (fun i => (Y i).n (r i)) (count R r) :=
  (H.endpoint.div (Twin.self r) (isBigO_refl _ _) (isBigO_refl _ _)
    (H.zoom.rp.mono fun _ hi => hi.ne')).pow 2

theorem z : Twin (line l) (axes d) (atLine X Leg.z) (atLine Y Leg.z)
    (fun p => R p.1*(1-p.2)) :=
  ((H.angle.times H.endpoint).comp (line_fst l)).mul (Twin.self (fun p : ι × ℝ => 1-p.2))

theorem z_rel : Twin (line l) (axes d) (atLine X Leg.z) (atLine Y Leg.z) (axes R) :=
  H.z.trans ((isBigO_refl (axes R) _).right_order
    (IsBigO.by_pos ((line_mem l).mono fun _ hp =>
      ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩)))

theorem pos : Twin (line l) (axes d) (atLine X Leg.atPos) (atLine Y Leg.atPos) (fun _ => 1) :=
  (H.voltage.comp (line_fst l)).pair (H.z_rel.trans (H.zoom.bounded.comp_tendsto (line_fst l)))

end Common
end KineticCanards.Passage
