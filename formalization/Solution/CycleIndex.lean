module
public import Solution.LagResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Four consecutive closed pieces per excursion, indexed backwards from the latest maximum. -/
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


def idx : Stage → ℕ → ℕ
  | uR,n => 4*n
  | uL,n => 4*n+1
  | dL,n => 4*n+2
  | dR,n => 4*n+3

def side (m : ℕ) := if m%4 = 0 then uR else if m%4 = 1 then uL else
  if m%4 = 2 then dL else dR

@[simp] theorem idx_div (j : Stage) (n : ℕ) : idx j n/4 = n := by
  cases j <;> simp only [idx] <;> omega
@[simp] theorem idx_side (j : Stage) (n : ℕ) : side (idx j n) = j := by
  cases j <;> norm_num [idx,side,Nat.mul_add_mod_self_left]

@[simp] theorem from_idx (m : ℕ) : idx (side m) (m/4) = m := by
  unfold side; split_ifs <;> simp only [idx] <;> omega

theorem idx_add (j : Stage) (n a : ℕ) : idx j (n+a) = idx j n+4*a := by
  cases j <;> simp only [idx] <;> omega

theorem glued_iff {E : Type*} {f : Signal E} : glued f ↔ ∀ n,
    f (idx uL n) 1 = f (idx uR n) 0 ∧ f (idx dL n) 1 = f (idx uL n) 0 ∧
    f (idx dR n) 1 = f (idx dL n) 0 ∧ f (idx uR (n+1)) 1 = f (idx dR n) 0 := by
  constructor
  · intro h n
    refine ⟨h (idx uR n),h (idx uL n),h (idx dL n),?_⟩
    rw [show idx uR (n+1) = idx dR n+1 by simp [idx]; omega]
    exact h _
  intro h m
  suffices hh : ∀ j n, f (idx j n+1) 1 = f (idx j n) 0 by simpa using hh (side m) (m/4)
  intro j n
  cases j with
  | uR => exact (h n).1
  | uL => exact (h n).2.1
  | dL => exact (h n).2.2.1
  | dR =>
    rw [show idx dR n+1 = idx uR (n+1) by simp [idx]; omega]
    exact (h n).2.2.2

def rows (l : Filter ι) := across l fun _ => (univ : Set ℕ)
def row (r : ι → ℝ) (i : ι × ℕ) := r i.1
def place (j : Stage) (p : (ι × ℕ) × ℝ) : Zone ι := (p.1.1,idx j p.1.2,p.2)

theorem rows_iff {F : ι × ℕ → Prop} :
    (∀ᶠ i in rows l, F i) ↔ ∀ᶠ i in l, ∀ n, F (i,n) := by
  simp only [rows,across_iff,mem_univ,true_implies]
theorem rows_fst (l : Filter ι) : Tendsto Prod.fst (rows l) l := across_fst ..

theorem on_stages {F : Zone ι → Prop} :
    (∀ᶠ p in zone l, F p) ↔ ∀ j, ∀ᶠ p in line (rows l), F (place j p) := by
  simp only [zone_iff,line,rows,across_iff,mem_univ,true_implies]
  constructor
  · exact fun h j => h.mono fun _ hi n => hi (idx j n)
  intro h
  filter_upwards [h uR,h uL,h dL,h dR] with i h₁ h₂ h₃ h₄
  have hh (j : Stage) (n : ℕ) (t : ℝ) (ht : t ∈ seg) : F (i,idx j n,t) := by
    cases j
    · exact h₄ _ _ ht
    · exact h₃ _ _ ht
    · exact h₂ _ _ ht
    exact h₁ _ _ ht
  exact fun m t ht => by simpa using hh (side m) (m/4) t ht

theorem stage_map (l : Filter ι) (j : Stage) :
    Tendsto (place j) (line (rows l)) (zone l) :=
  tendsto_iff_forall_eventually_mem.mpr fun _ h => on_stages.mp h j

theorem by_stage {f g : Zone ι → ℝ}
    (H : ∀ j : Stage, (fun p => f (place j p)) =O[line (rows l)] fun p => g (place j p)) :
    f =O[zone l] g := by
  choose C _ hc using fun j => (H j).exists_pos
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  exact isBigO_iff.mpr ⟨B,on_stages.mpr fun j => (hc j).bound.mono fun p hp =>
    hp.trans (mul_le_mul_of_nonneg_right (hB (mem_range_self j)) (norm_nonneg _))⟩

theorem twin_stage {f g W : Zone ι → ℝ}
    (H : ∀ j : Stage, Twin (line (rows l)) (axes (row d))
      (fun p => f (place j p)) (fun p => g (place j p)) (fun p => W (place j p))) :
    Twin (zone l) (lift d) f g W :=
  ⟨by_stage (fun j => (H j).fst),by_stage (fun j => (H j).snd),by_stage (fun j => (H j).diff)⟩
end KineticCanards.Circuit
