module
public import Solution.ArcAssembly
public import Solution.SmoothDensity
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Coordinates of a history are indexed towards the past. For estimates
we keep the supremum norm as a pointwise bound on ordinary sequences. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.History

abbrev Seq := ℕ → ℝ

def Box (d : ℝ) (x : Seq) := ∀ i, |x i| ≤ d

def Near (r : ℝ) (x y : Seq) := ∀ i, |x i - y i| ≤ r

def drop (n : ℕ) (x : Seq) : Seq := fun i => x (n+i)

variable {d r : ℝ} {x y : Seq}

@[simp] theorem drop_zero (x : Seq) : drop 0 x = x := by funext; simp [drop]

@[simp] theorem drop_origin (n : ℕ) : drop n 0 = 0 := rfl

theorem drop_drop (i j : ℕ) (x : Seq) : drop j (drop i x) = drop (i+j) x := by
  funext n
  simp [drop,Nat.add_assoc]

theorem Box.drop_any (hx : Box d x) (n : ℕ) : Box d (drop n x) := fun i => hx (n+i)
theorem Near.drop_any (hx : Near r x y) (n : ℕ) : Near r (drop n x) (drop n y) :=
  fun i => hx (n+i)

theorem Box.zero (hd : 0 ≤ d) : Box d 0 := by intro; simpa using hd

theorem Box.near_zero (hx : Box d x) : Near d x 0 := by simpa [Near,Box] using hx

theorem Near.nonneg (h : Near r x y) : 0 ≤ r := (abs_nonneg _).trans (h 0)

abbrev Tube (d : ℝ) := BoundedContinuousFunction ℕ (Icc (-d) d)

def read (f : Tube d) : Seq := fun i => (f i).val

theorem read_box (f : Tube d) : Box d (read f) := fun i => abs_le.mpr (f i).property

def pack (hx : Box d x) : Tube d :=
  BoundedContinuousFunction.mkOfDiscrete (fun i => ⟨x i,abs_le.mp (hx i)⟩) (2*d)
    (fun i j => by
      change dist (x i) (x j) ≤ _
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [hx i,hx j]))

theorem read_near (f g : Tube d) : Near (dist f g) (read f) (read g) := by
  intro i
  rw [← Real.dist_eq]
  exact BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) i

theorem box_fixed {F : Seq → Seq} (hd : 0 ≤ d)
    (hF : ∀ {x}, Box d x → Box d (F x))
    (hL : ∀ {x y r}, Box d x → Box d y → Near r x y → Near (r/2) (F x) (F y)) :
    ∃ x, Box d x ∧ F x = x := by
  let G := fun f : Tube d => pack (hF (read_box f))
  have hG : ContractingWith (1/2) G := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro i
    change dist (F (read f) i) (F (read g) i) ≤ _
    rw [Real.dist_eq]
    norm_num
    linarith [hL (read_box f) (read_box g) (read_near f g) i]
  obtain ⟨f,hf,_⟩ := hG.exists_fixedPoint (pack (Box.zero hd)) (edist_ne_top _ _)
  exact ⟨read f,read_box f,congrArg read hf⟩

end KineticCanards.History
