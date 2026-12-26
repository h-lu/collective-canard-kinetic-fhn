module
public import Solution.PastMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Couplings of the finite ensembles after deleting arbitrary numbers of terminal pieces. -/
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
structure Slice where
  path : Path
  skip : ℕ

namespace Slice
variable (u : Slice)
def input := u.path.offset u.skip
def cloud (K b : ℝ) (i : ℕ) := u.path.cloud K b (i+u.skip)
def law (K b : ℝ) (i : ℕ) := u.path.law K b (i+u.skip)
def env (K b : ℝ) (i : ℕ) (m : Index) := u.input.env i m (u.cloud K b i m)

theorem step (K b : ℝ) (i n k : ℕ) :
    u.cloud K b i (n,k+1) =
      (u.cloud K b i (n,k)).step (envStep K b u.input.r u.input.σ (√(dt n)) (u.env K b i (n,k))) :=
  Mesh.step (u.path.update K b) id (fun _ => .pure 0) (i+u.skip) n k

theorem join (K b : ℝ) {i n : ℕ} (hi : i+u.skip < n) :
    u.cloud K b (i+1) (n,n+1) = u.cloud K b i (n,0) := by
  unfold cloud
  rw [Nat.add_right_comm]
  exact Mesh.join _ id _ hi

theorem safe (P : Params K b) (H : u.path.Valid) (i : ℕ) :
    ∀ᶠ m in whole, Safe u.input.r (u.cloud K b i m) := by
  apply across_iff.mpr
  filter_upwards [H.steps,refining.eventually (eventually_ge_atTop (i+u.skip))] with n hs hn
  exact u.path.cloud_safe P H hs _ hn

theorem control (P : Params K b) (H : u.path.Valid) (i : ℕ) : Controlled whole (u.cloud K b i) :=
  Safe.control H.small.1 (u.safe P H i)

theorem fixed (P : Params K b) (H : u.path.Valid) (i : ℕ) {s : ℝ} (hs : s ∈ seg) :
    Tendsto (fun n => (u.cloud K b i (node n s)).law) fine (𝓝 (u.law K b i s)) := by
  apply Controlled.limit (X := fun n => u.cloud K b i (node n s)) ultra
  exact Safe.control H.small.1 (((node_along hs).mono_right (along_whole s)).eventually (u.safe P H i))

theorem glued_law (P : Params K b) (H : u.path.Valid) : glued (u.law K b) := by
  intro i
  apply tendsto_nhds_unique ((u.fixed P H _ (by simp : (1:ℝ) ∈ seg)).congr' _) (u.fixed P H _ (by simp))
  filter_upwards [refining.eventually (eventually_gt_atTop (i+u.skip))] with n hn
  change i+u.skip < n at hn
  rw [node_zero,node_one,u.join K b hn]

end Slice

namespace Pair
variable (K b : ℝ) (u v : Slice)

def setting (i : ℕ) (m : Index) : Setting := (√(dt m.1),u.env K b i m,v.env K b i m)
def update (i : ℕ) (m : Index) (Z : Cloud Duo) :=
  Z.step (pairStep K b u.input.r u.input.σ v.input.r v.input.σ (setting K b u v i m))

def origin (u v : Slice) (n : ℕ) := n-(u.skip+v.skip)

def start (n : ℕ) :=
  (u.cloud K b (origin u v n) (n,0)).bind (fun p => (v.cloud K b (origin u v n) (n,0)).push (fun q => (p,q)))

def joint := sweep (update K b u v) (origin u v) (start K b u v)
def law (i : ℕ) := read (joint K b u v i)

structure Agrees (i : ℕ) (m : Index) (Z : Cloud Duo) : Prop where
  left : ∀ f, Z.avg (fun p => f p.1) = (u.cloud K b i m).avg f
  right : ∀ f, Z.avg (fun p => f p.2) = (v.cloud K b i m).avg f

theorem init (n : ℕ) : Agrees K b u v (origin u v n) (n,0) (start K b u v n) := by
  constructor <;> intro f <;> simp only [start,Cloud.avg_bind,Cloud.avg_push,Cloud.const]

theorem agree_step {i n k : ℕ} {Z : Cloud Duo} (H : Agrees K b u v i (n,k) Z) :
    Agrees K b u v i (n,k+1) (update K b u v i (n,k) Z) := by
  constructor
  · intro f
    rw [update,Cloud.avg_step,Slice.step,Cloud.avg_step]
    exact H.left (fun p => (f (envStep K b u.input.r u.input.σ (√(dt n)) (u.env K b i (n,k)) p 1)+f (envStep K b u.input.r u.input.σ (√(dt n)) (u.env K b i (n,k)) p (-1)))/2)
  intro f
  rw [update,Cloud.avg_step,Slice.step,Cloud.avg_step]
  exact H.right (fun p => (f (envStep K b v.input.r v.input.σ (√(dt n)) (v.env K b i (n,k)) p 1)+f (envStep K b v.input.r v.input.σ (√(dt n)) (v.env K b i (n,k)) p (-1)))/2)

end Pair
end KineticCanards.Response
