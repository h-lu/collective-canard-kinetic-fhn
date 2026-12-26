module
public import Solution.DriftMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Stop one coordinate of the common-noise ensemble at a prescribed grid time. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Mesh
namespace Two
variable {u : Slice} {i n j k : ℕ} {s : ℝ}

def setting (K b : ℝ) (u : Slice) (i : ℕ) (m : Index) : Setting :=
  (√(dt m.1),0,u.env K b i m)

def diagonal (K b : ℝ) (u : Slice) (i : ℕ) (m : Index) :=
  (u.cloud K b i m).push (fun p => (p,p))

def chain (K b : ℝ) (u : Slice) (i n j : ℕ) : ℕ → Cloud Duo
  | 0 => diagonal K b u i (n,0)
  | k+1 => if k < j then diagonal K b u i (n,k+1)
    else (chain K b u i n j k).step
      (pairStep K b u.input.r u.input.σ u.input.r u.input.σ (setting K b u i (n,k)))

theorem diag (K b : ℝ) (u : Slice) (i n : ℕ) (hk : k ≤ j) :
    chain K b u i n j k = diagonal K b u i (n,k) := by
  cases k with
  | zero => rfl
  | succ k => rw [chain,ite_eq_left (show k < j from hk)]

theorem stop (K b r σ t : ℝ) (p : Plane) (a : ℝ) :
    envStep K b r σ t 0 p a = p := by
  ext e
  fin_cases e <;> simp [envStep,move,shiftU,shiftV,point]

theorem marginals (K b : ℝ) (u : Slice) (i n j k : ℕ) :
    (∀ f, (chain K b u i n j k).avg (fun p => f p.1) =
      (u.cloud K b i (n,min k j)).avg f) ∧
    (∀ f, (chain K b u i n j k).avg (fun p => f p.2) =
      (u.cloud K b i (n,k)).avg f) := by
  induction k with
  | zero => simp only [chain,diagonal,Cloud.avg_push,Nat.zero_min,implies_true,and_self]
  | succ k ih =>
    by_cases h : k < j
    · rw [diag _ _ _ _ _ (show k+1 ≤ j from h),min_eq_left (show k+1 ≤ j from h)]
      exact ⟨fun f => Cloud.avg_push ..,fun f => Cloud.avg_push ..⟩
    rw [chain,ite_eq_right h,min_eq_right (by omega : j ≤ k+1)]
    rw [min_eq_right (by omega : j ≤ k)] at ih
    constructor
    · intro f
      rw [Cloud.avg_step,← ih.1 f]
      simp only [pairStep,setting,stop,add_self_div_two]
    intro f
    rw [Cloud.avg_step,Slice.step,Cloud.avg_step]
    exact ih.2 (fun p => (f (envStep K b u.input.r u.input.σ (√(dt n)) (u.env K b i (n,k)) p 1)
      +f (envStep K b u.input.r u.input.σ (√(dt n)) (u.env K b i (n,k)) p (-1)))/2)

def cuts := across whole (fun _ => (univ : Set ℕ))
def ensemble (K b : ℝ) (u : Slice) (i : ℕ) (p : Index × ℕ) :=
  chain K b u i p.1.1 p.2 p.1.2

theorem control (P : Params K b) (H : u.path.Valid) (i : ℕ) :
    Controlled cuts (ensemble K b u i) := by
  apply Controlled.pair
  · intro a
    obtain ⟨C,hc,he⟩ := u.control P H i a
    refine ⟨C,hc,across_iff.mpr (across_iff.mpr ?_)⟩
    filter_upwards [across_iff.mp he] with n hn
    intro k hk j _
    rw [Cloud.avg_push,ensemble,(marginals K b u i n j k).1 (fun p => growth p^a)]
    exact hn _ ((min_le_left k j).trans (show k ≤ n+1 from hk))
  intro a
  obtain ⟨C,hc,he⟩ := u.control P H i a
  refine ⟨C,hc,across_iff.mpr ?_⟩
  filter_upwards [he] with m hm
  intro j _
  rw [Cloud.avg_push,ensemble,(marginals K b u i m.1 j m.2).2 (fun p => growth p^a)]
  exact hm

end Two
end KineticCanards.Response
