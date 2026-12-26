module
public import Solution.GridOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A finite past of whole pieces, with an exact join at each piece boundary. -/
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
abbrev Signal (E : Type*) := ℕ → ℝ → E
def glued (f : Signal E) := ∀ i, f (i+1) 1 = f i 0
def Piecewise (f : Signal E) [TopologicalSpace E] := ∀ i, ContinuousOn (f i) seg
def Limited (f : Signal ℝ) := ∃ B ≥ 0, ∀ i, ∀ s ∈ seg, |f i s| ≤ B

structure Path where
  r : ℝ
  σ : ℝ
  c : Signal ℝ
  x : Signal ℝ

structure Path.Valid (u : Path) : Prop where
  small : u.r ∈ Icc 0 1
  clock : Piecewise u.c
  mean : Piecewise u.x
  pos : ∀ i, ∀ s ∈ seg, 0 < u.c i s
  upper : Limited u.c
  bound : Limited u.x

structure Params (K b : ℝ) : Prop where
  strong : 128 ≤ K
  coupling : b ∈ Icc (1/4) 1

def cubic (σ x : ℝ) (p : Plane) := Poisson.H ((σ,x),p 0)
def feedback (σ x : ℝ) (X : Cloud Plane) := sat (σ*X.avg (cubic σ x))

namespace Path
variable (u : Path)
def offset (k : ℕ) : Path := ⟨u.r,u.σ,fun i => u.c (i+k),fun i => u.x (i+k)⟩
def env (i : ℕ) (m : Index) (X : Cloud Plane) : Env :=
  (u.c i (time m),u.x i (time m),feedback u.σ (u.x i (time m)) X)
def update (K b : ℝ) (i : ℕ) (m : Index) (X : Cloud Plane) :=
  X.step (envStep K b u.r u.σ (√(dt m.1)) (u.env i m X))

theorem Valid.offset {u : Path} (h : u.Valid) (k : ℕ) : (u.offset k).Valid := by
  obtain ⟨M,hm,hh⟩ := h.upper
  obtain ⟨L,hl,he⟩ := h.bound
  exact ⟨h.small,fun _ => h.clock _,fun _ => h.mean _,fun _ => h.pos _,
    ⟨M,hm,fun _ => hh _⟩,⟨L,hl,fun _ => he _⟩⟩

def Steps (u : Path) (n : ℕ) := ∀ i, ∀ s ∈ seg, dt n*u.c i s ≤ 1/64

theorem Valid.steps {u : Path} (h : u.Valid) : ∀ᶠ n in fine, u.Steps n := by
  obtain ⟨M,hm,hh⟩ := h.upper
  filter_upwards [(Mesh.zero.mul_const M).eventually
    (ge_mem_nhds (show (0:ℝ)*M < 1/64 by norm_num))] with n hn
  exact fun i s hs => (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hh i s hs)) (Mesh.pos n).le).trans hn

theorem safe (P : Params K b) (H : u.Valid) {m : Index} (hm : good m)
    (hs : u.Steps m.1) (i : ℕ) {X : Cloud Plane} (hx : Safe u.r X) :
    Safe u.r (u.update K b i m X) := by
  unfold update envStep env
  simp only [sq_sqrt (Mesh.pos m.1).le]
  exact hx.step P.strong P.coupling H.small ⟨mul_nonneg (Mesh.pos _).le
    (H.pos _ _ (Mesh.mem hm)).le,hs _ _ (Mesh.mem hm)⟩ (sat_bound _) _ _

end Path

namespace Mesh

abbrev Array (E : Type*) := ℕ → Index → Cloud E
abbrev Step (E : Type*) := ℕ → Index → Cloud E → Cloud E

def travel (f : Step E) (i n : ℕ) (X : Cloud E) : ℕ → Cloud E
| 0 => X
| k+1 => f i (n,k) (travel f i n X k)

def base (f : Step E) (o : ℕ → ℕ) (n : ℕ) (X : Cloud E) : ℕ → Cloud E
| 0 => X
| k+1 => travel f (o n-k) n (base f o n X k) (n+1)

def sweep (f : Step E) (o : ℕ → ℕ) (init : ℕ → Cloud E) (i : ℕ) (m : Index) :=
  travel f i m.1 (base f o m.1 (init m.1) (o m.1-i)) m.2

theorem start (f : Step E) (o : ℕ → ℕ) (init : ℕ → Cloud E) (n : ℕ) : sweep f o init (o n) (n,0) = init n := by
  simp [sweep,travel,base]

theorem step (f : Step E) (o : ℕ → ℕ) (init : ℕ → Cloud E) (i n k : ℕ) :
    sweep f o init i (n,k+1) = f i (n,k) (sweep f o init i (n,k)) := by
  rw [sweep,sweep]; exact travel.eq_2 ..

theorem join (f : Step E) (o : ℕ → ℕ) (init : ℕ → Cloud E) {n i : ℕ} (hi : i < o n) :
    sweep f o init (i+1) (n,n+1) = sweep f o init i (n,0) := by
  simp only [sweep,travel]
  rw [show o n-i = (o n-(i+1))+1 by omega,base,show o n-(o n-(i+1)) = i+1 by omega]
  rfl

theorem invariant (f : Step E) (o : ℕ → ℕ) (init : ℕ → Cloud E) (n : ℕ) {P : ℕ → ℕ → Cloud E → Prop}
    (ha : P (o n) 0 (init n))
    (hb : ∀ i < o n, ∀ Z, P (i+1) (n+1) Z → P i 0 Z)
    (hc : ∀ i ≤ o n, ∀ k ≤ n, ∀ Z, P i k Z → P i (k+1) (f i (n,k) Z)) :
    ∀ i ≤ o n, ∀ k ≤ n+1, P i k (sweep f o init i (n,k)) := by
  suffices hd : ∀ a ≤ o n, ∀ k ≤ n+1, P (o n-a) k (sweep f o init (o n-a) (n,k)) by
    intro i hi k hk
    simpa [Nat.sub_sub_self hi] using hd (o n-i) (Nat.sub_le ..) k hk
  intro a ha'
  induction a with
  | zero =>
    intro k hk
    induction k with
    | zero => rw [Nat.sub_zero,start]; exact ha
    | succ k ih => rw [step]; exact hc _ (Nat.sub_le ..) k (by omega) _ (ih (by omega))
  | succ a ih =>
    intro k hk
    induction k with
    | zero =>
      have hh : o n-(a+1) < o n := by omega
      rw [← join f o init hh]
      apply hb _ hh
      rw [show o n-(a+1)+1 = o n-a by omega]
      exact ih (by omega) _ le_rfl
    | succ k hi => rw [step]; exact hc _ (Nat.sub_le ..) k (by omega) _ (hi (by omega))

end Mesh

namespace Path
variable (u : Path)
def cloud (K b : ℝ) := sweep (u.update K b) id (fun _ => .pure 0)
def law (K b : ℝ) : Signal (ProbabilityMeasure Plane) := fun i => read (u.cloud K b i)

theorem cloud_safe (P : Params K b) (H : u.Valid) {n : ℕ} (hs : u.Steps n) :
    ∀ i ≤ n, ∀ k ≤ n+1, Safe u.r (u.cloud K b i (n,k)) :=
  invariant _ id _ n (P := fun _ _ => Safe u.r) (Safe.zero _) (fun _ _ _ => id)
    (fun i _ k hk _ hv => u.safe P H (m := (n,k)) (Nat.le_succ_of_le hk) hs i hv)

end Path
end KineticCanards.Response
