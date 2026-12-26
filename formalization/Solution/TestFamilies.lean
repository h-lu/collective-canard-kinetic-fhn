module
public import Solution.PairEquality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Smooth test families with common polynomial bounds of each order. -/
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


def Poly (φ : ι → ℝ → ℝ) := ∃ m : ℕ, ∃ C > 0, ∀ i u, |φ i u| ≤ C*(1+|u|)^m

namespace Poly
theorem scalar (h : ∃ B, ∀ i, |d i| ≤ B) : Poly (fun i _ => d i) := by
  obtain ⟨B,hB⟩ := h
  exact ⟨0,|B|+1,by positivity,fun i u => by simpa using (hB i).trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))⟩

theorem const (b : ℝ) : Poly (fun _ : ι => fun _ => b) := scalar ⟨|b|,fun _ => le_rfl⟩
theorem coord : Poly (fun _ : ι => fun u => u) :=
  ⟨1,1,one_pos,fun i u => by simp⟩

theorem extend (h : Poly φ) :
    ∃ m : ℕ, ∃ C > 0, ∀ n ≥ m, ∀ i u, |φ i u| ≤ C*(1+|u|)^n := by
  obtain ⟨m,C,hc,h⟩ := h
  exact ⟨m,C,hc,fun n hn i u => (h i u).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) hn) hc.le)⟩

theorem mono (h : Poly φ) (ha : ∀ i u, |ψ i u| ≤ |φ i u|) : Poly ψ := by
  obtain ⟨m,C,hc,h⟩ := h
  exact ⟨m,C,hc,fun i u => (ha i u).trans (h i u)⟩

theorem congr (h : Poly φ) (ha : ∀ i u, φ i u = ψ i u) : Poly ψ :=
  h.mono fun i u => le_of_eq (by rw [ha])

theorem reindex (h : Poly φ) (p : κ → ι) : Poly (fun j => φ (p j)) := by
  obtain ⟨m,C,hc,h⟩ := h
  exact ⟨m,C,hc,fun i => h (p i)⟩

theorem add (h : Poly φ) (g : Poly ψ) : Poly (fun i u => φ i u+ψ i u) := by
  obtain ⟨m,C,hc,h⟩ := h.extend
  obtain ⟨n,D,hd,g⟩ := g.extend
  exact ⟨m+n,C+D,by positivity,fun i u => by
    rw [add_mul]; exact (abs_add_le ..).trans (add_le_add (h _ (by omega) _ _) (g _ (by omega) _ _))⟩

theorem neg (h : Poly φ) : Poly (fun i u => -φ i u) := h.mono fun _ _ => by rw [abs_neg]

theorem sub (h : Poly φ) (g : Poly ψ) : Poly (fun i u => φ i u-ψ i u) := by
  simp only [sub_eq_add_neg]; exact h.add g.neg

theorem mul (h : Poly φ) (g : Poly ψ) : Poly (fun i u => φ i u*ψ i u) := by
  obtain ⟨m,C,hc,h⟩ := h
  obtain ⟨n,D,hd,g⟩ := g
  refine ⟨m+n,C*D,by positivity,fun i u => ?_⟩
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (h i u) (g i u) (abs_nonneg _) (by positivity)

theorem envelope (g : Poly ψ) : ∃ n : ℕ, ∃ D > 0, ∀ i u, 1+|ψ i u| ≤ D*(1+|u|)^n := by
  obtain ⟨n,D,hd,g⟩ := g
  refine ⟨n,D+1,by positivity,fun i u => ?_⟩
  rw [add_mul,one_mul,add_comm (D*_)]
  exact add_le_add (one_le_pow₀ (by simp)) (g i u)

theorem comp (h : Poly φ) (g : Poly ψ) : Poly (fun i u => φ i (ψ i u)) := by
  obtain ⟨m,C,hc,h⟩ := h
  obtain ⟨n,D,hd,g⟩ := g.envelope
  refine ⟨n*m,C*D^m,by positivity,fun i u => ?_⟩
  rw [pow_mul,mul_assoc,← mul_pow]
  exact (h i _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (g i u) _) hc.le)

theorem pow (h : Poly φ) (m : ℕ) : Poly (fun i u => φ i u^m) := by
  induction m with
  | zero => simp only [pow_zero]; exact const _
  | succ m ih => simp only [pow_succ]; exact ih.mul h

end Poly

abbrev jet (n : ℕ) (f : ℝ → ℝ) := iteratedDeriv n f

def Through (n : ℕ) (φ : ι → ℝ → ℝ) := ∀ j ≤ n, Poly fun i => jet j (φ i)
structure Bundle (φ : ι → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (φ i)
  bound : ∀ n, Poly fun i => jet n (φ i)

def Nice (f : ℝ → ℝ) := Bundle (fun _ : Unit => f)
def Box (s : Set (ℝ → ℝ)) := Bundle (fun i : s => i.val)

theorem jet_smooth (h : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (jet n f) := by
  induction n with
  | zero => simpa [jet]
  | succ n ih =>
    rw [jet,iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem jet_deriv (h : ContDiff ℝ ∞ f) (n : ℕ) (u : ℝ) : HasDerivAt (jet n f) (jet (n+1) f u) u := by
  rw [show jet (n+1) f = deriv (jet n f) from iteratedDeriv_succ]
  exact ((contDiff_infty_iff_deriv.mp (jet_smooth h n)).1 u).hasDerivAt

end Tests
end KineticCanards.Response
