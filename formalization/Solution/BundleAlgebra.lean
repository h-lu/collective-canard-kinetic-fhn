module
public import Solution.TestFamilies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Calculus on bounded families of tests. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

namespace Tests
variable {f g a : ℝ → ℝ} {n m : ℕ} {B C : ℝ}
variable {φ ψ ξ : ι → ℝ → ℝ} {d e : ι → ℝ}


namespace Through
theorem zero : Through 0 φ ↔ Poly φ := by simp [Through,jet]
theorem value (h : Through n φ) : Poly φ := by simpa [jet] using h 0 (Nat.zero_le _)

theorem succ : Through (n+1) φ ↔ Poly φ ∧ Through n (fun i => deriv (φ i)) := by
  refine ⟨fun h => ⟨h.value,fun j hj => ?_⟩,fun h j hj => ?_⟩
  · simpa only [jet,iteratedDeriv_succ'] using h (j+1) (by omega)
  cases j with
  | zero => simpa [jet] using h.1
  | succ j => simpa only [jet,iteratedDeriv_succ'] using h.2 j (by omega)

theorem down (h : Through (n+1) φ) : Through n φ := fun j hj => h _ (by omega)
theorem slope (h : Through (n+1) φ) : Through n (fun i => deriv (φ i)) := (succ.mp h).2

theorem add (h : Through n φ) (g : Through n ψ)
    (hf : ∀ i, ContDiff ℝ ∞ (φ i)) (hg : ∀ i, ContDiff ℝ ∞ (ψ i)) :
    Through n (fun i u => φ i u+ψ i u) := by
  intro j hj
  exact ((h _ hj).add (g _ hj)).congr fun i u => (iteratedDeriv_add
    ((hf i).of_le (by simp : (j : ℕ∞ω) ≤ ∞)).contDiffAt
    ((hg i).of_le (by simp : (j : ℕ∞ω) ≤ ∞)).contDiffAt).symm

theorem mul (h : Through n φ) (g : Through n ψ)
    (hf : ∀ i, ContDiff ℝ ∞ (φ i)) (hg : ∀ i, ContDiff ℝ ∞ (ψ i)) :
    Through n (fun i u => φ i u*ψ i u) := by
  induction n generalizing φ ψ with
  | zero => exact zero.mpr (h.value.mul g.value)
  | succ n ih =>
    apply succ.mpr
    refine ⟨h.value.mul g.value,?_⟩
    have hf' := fun i => (contDiff_infty_iff_deriv.mp (hf i)).2
    have hg' := fun i => (contDiff_infty_iff_deriv.mp (hg i)).2
    have he : (fun i => deriv (fun u => φ i u*ψ i u)) =
        fun i u => deriv (φ i) u*ψ i u+φ i u*deriv (ψ i) u := by
      funext i u
      exact deriv_fun_mul ((hf i).differentiable (by simp) u) ((hg i).differentiable (by simp) u)
    rw [he]
    exact (ih h.slope g.down hf' hg).add (ih h.down g.slope hf hg')
      (fun i => (hf' i).mul (hg i)) (fun i => (hf i).mul (hg' i))

theorem comp (h : Through n φ) (g : Through n ψ)
    (hf : ∀ i, ContDiff ℝ ∞ (φ i)) (hg : ∀ i, ContDiff ℝ ∞ (ψ i)) :
    Through n (fun i u => φ i (ψ i u)) := by
  induction n generalizing φ with
  | zero => exact zero.mpr (h.value.comp g.value)
  | succ n ih =>
    apply succ.mpr
    refine ⟨h.value.comp g.value,?_⟩
    have hf' := fun i => (contDiff_infty_iff_deriv.mp (hf i)).2
    have he : (fun i => deriv (fun u => φ i (ψ i u))) =
        fun i u => deriv (φ i) (ψ i u)*deriv (ψ i) u := by
      funext i u
      exact (((hf i).differentiable (by simp) _).hasDerivAt.comp u
        ((hg i).differentiable (by simp) u).hasDerivAt).deriv
    rw [he]
    exact (ih h.slope g.down hf').mul g.slope (fun i => (hf' i).comp (hg i))
      fun i => (contDiff_infty_iff_deriv.mp (hg i)).2

end Through

namespace Bundle

theorem poly (h : Bundle φ) : Poly φ := by simpa [jet] using h.bound 0
theorem through (h : Bundle φ) (n : ℕ) : Through n φ := fun _ _ => h.bound _
theorem of_through (h : ∀ i, ContDiff ℝ ∞ (φ i)) (hg : ∀ n, Through n φ) :
    Bundle φ := ⟨h,fun n => hg n n le_rfl⟩
theorem slope (h : Bundle φ) : Bundle (fun i => deriv (φ i)) :=
  of_through (fun i => (contDiff_infty_iff_deriv.mp (h.smooth i)).2) fun n => (h.through (n+1)).slope

theorem scalar (h : ∃ B, ∀ i, |d i| ≤ B) : Bundle (fun i _ => d i) := by
  refine ⟨fun _ => contDiff_const,fun n => (Poly.scalar h).mono fun i u => ?_⟩
  simp only [jet,iteratedDeriv_const]
  split <;> simp

theorem const (a : ℝ) : Bundle (fun _ : ι => fun _ => a) := scalar ⟨|a|,fun _ => le_rfl⟩

theorem coord : Bundle (fun _ : ι => fun u => u) := by
  refine ⟨fun _ => contDiff_id,fun n => ⟨1,1,one_pos,fun i u => ?_⟩⟩
  change |iteratedDeriv n id u| ≤ _
  rw [iteratedDeriv_id]
  split_ifs <;> simp
  positivity

theorem reindex (h : Bundle φ) (p : κ → ι) : Bundle (fun j => φ (p j)) :=
  ⟨fun j => h.smooth (p j),fun n => (h.bound n).reindex p⟩
theorem nice (h : Bundle φ) (i : ι) : Nice (φ i) := h.reindex (fun _ => i)
theorem congr (h : Bundle φ) (he : ∀ i u, φ i u = ψ i u) : Bundle ψ :=
  (show φ = ψ from funext fun i => funext (he i)) ▸ h

theorem add (h : Bundle φ) (g : Bundle ψ) : Bundle (fun i u => φ i u+ψ i u) :=
  of_through (fun i => (h.smooth i).add (g.smooth i)) fun n =>
    (h.through n).add (g.through n) h.smooth g.smooth
theorem mul (h : Bundle φ) (g : Bundle ψ) : Bundle (fun i u => φ i u*ψ i u) :=
  of_through (fun i => (h.smooth i).mul (g.smooth i)) fun n =>
    (h.through n).mul (g.through n) h.smooth g.smooth
theorem comp (h : Bundle φ) (g : Bundle ψ) : Bundle (fun i u => φ i (ψ i u)) :=
  of_through (fun i => (h.smooth i).comp (g.smooth i)) fun n =>
    (h.through n).comp (g.through n) h.smooth g.smooth
theorem neg (h : Bundle φ) : Bundle (fun i u => -φ i u) := by
  simpa using (const (-1)).mul h
theorem sub (h : Bundle φ) (g : Bundle ψ) : Bundle (fun i u => φ i u-ψ i u) := by
  simp only [sub_eq_add_neg]; exact h.add g.neg
theorem pow (h : Bundle φ) (n : ℕ) : Bundle (fun i u => φ i u^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem range (h : Bundle φ) : Box (Set.range φ) := by
  choose p hp using (fun i : Set.range φ => i.property)
  exact (h.reindex p).congr fun i u => congrFun (hp i) u

end Bundle
theorem Box.bundle {s : Set (ℝ → ℝ)} (h : Box s) (hp : ∀ i, φ i ∈ s) : Bundle φ :=
  Bundle.reindex h (fun i => (⟨φ i,hp i⟩ : s))
theorem Box.nice {s : Set (ℝ → ℝ)} (h : Box s) (hf : f ∈ s) : Nice f :=
  Bundle.nice h ⟨f,hf⟩
end Tests
end KineticCanards.Response
