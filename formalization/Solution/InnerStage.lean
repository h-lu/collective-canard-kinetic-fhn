module
public import Solution.CrossingReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two inner segments in an orientation directed toward the fold. -/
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


abbrev Spot (ι : Type*) := (ι × ℕ) × ℝ
def near (l : Filter ι) (a : ℝ) := Inner (rows l) a
def base (u : ι → ℝ) (p : Spot ι) := u p.1.1
def shift (j : Stage) (p : Spot ι) := (p.1,j.root p.2)
def site (j : Stage) (p : Spot ι) := place j (shift j p)
def scan {E : Type*} (j : Stage) (F : Zone ι → E) (p : Spot ι) := F (site j p)
def wrap {E : Type*} (j : Stage) (F : Zone ι → E) (i : ι × ℕ) (t : ℝ) := F (site j (i,t))
def extent (P : Physical K b Rm) (ρ : ℝ) (r : ι → ℝ) (X : ι → Tape) (j : Stage)
    (i : ι × ℕ) := (blocks X i).endpt P (fitted P ρ (row r) (blocks X) i) j
def Band (a : ℝ) := a ∈ Ico (3/4:ℝ) 1
def height (R : ι → ℝ) (p : Spot ι) := R p.1.1*(1-p.2)
def dragSize (R r : ι → ℝ) := Seam.friction (count (row R) (row r))

theorem root_root (j : Stage) (t : ℝ) : j.root (j.root t) = t := by
  cases j <;> simp [Stage.root]
theorem coord_root (j : Stage) (t : ℝ) : j.coord (j.root t) = t^2 := by
  rw [Stage.coord,root_root]
theorem up_dir (hj : j.rising = true) : j.dir = -j.sign := by
  cases j <;> first | contradiction | norm_num [dir,sign]

theorem near_rows (l : Filter ι) (a : ℝ) : Tendsto Prod.fst (near l a) (rows l) :=
  across_fst ..
def origin (p : Spot ι) := p.1.1
theorem near_fst (l : Filter ι) (a : ℝ) : Tendsto (@origin ι) (near l a) l :=
  (rows_fst l).comp (near_rows l a)
theorem mem (l : Filter ι) (a : ℝ) : ∀ᶠ p in near l a, p.2 ∈ Ioo a 1 := across_mem ..

theorem Band.mem (ha : Band a) {t : ℝ} (ht : t ∈ Ioo a 1) : t ∈ middle :=
  ⟨lt_trans (lt_of_lt_of_le (by norm_num) ha.1) ht.1,ht.2⟩

theorem Band.closed (ha : Band a) : Icc a 1 ⊆ seg :=
  Icc_subset_Icc_left (le_trans (by norm_num) ha.1)

theorem Band.smaller (ha : Band a) (he : a < a') (hb : a' < 1) : Band a' :=
  ⟨ha.1.trans he.le,hb⟩

theorem narrow (l : Filter ι) (he : a ≤ a') : Tendsto id (near l a') (near l a) :=
  across_map (near_rows l _) ((mem l _).mono fun _ h => ⟨he.trans_lt h.1,h.2⟩)

theorem near_site (l : Filter ι) (j : Stage) (ha : Band a) :
    Tendsto (site j) (near l a) (zone l) :=
  (stage_map l j).comp (across_map (near_rows l a)
    ((mem l _).mono fun _ h => j.root_mem (ha.closed (Ioo_subset_Icc_self h))) :
      Tendsto (shift j) (near l a) (line (rows l)))

theorem near_up (l : Filter ι) (ha : Band a) :
    Tendsto (fun p : Spot ι => (p.1,p.2^2)) (near l a) (Inner (rows l) (1/2)) := by
  refine across_map (p := fun p : Spot ι => (p.1,p.2^2)) (near_rows l a) ?_
  filter_upwards [mem l a] with p hp
  exact ⟨by nlinarith [ha.1,hp.1],by nlinarith [(ha.mem hp).1,hp.2]⟩

theorem site_z (j : Stage) (p : Spot ι) :
    scan j (zed P ρ r X) p = j.sign*extent P ρ r X j p.1*(1-p.2^2) := by
  simp only [scan,site,shift,place,zed,readAt,Tape.height,Tape.leg_idx,idx_side,Leg.height,
    coord_root]
  rfl

theorem site_slot (j : Stage) (p : Spot ι) : slot (site j p) = p.1 := by
  simp [slot,site,place,shift]

theorem site_size (hj : j.rising = true) (p : Spot ι) :
    scan j (primary R r) p = base r p^2 ∧
    scan j (secondary L R r) p =
      base r p^4*upWeight L (row R) (row r) (p.1,p.2^2) := by
  simp [scan,site,shift,place,primary,secondary,weight₁,weight₂,coord_root,size₁,size₂,
    hj,base,upWeight,row,count]

theorem base_comp {x y : ι → ℝ} (h : Twin l d x y w) (a : ℝ) :
    Twin (near l a) (base d) (base x) (base y) (base w) := h.comp (near_fst l a)

end Core
end KineticCanards.Circuit
