module
public import Solution.HistoryBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Inverting a sequence of scalar matching equations by a contraction.
The first maximum is free. The earlier maxima converge geometrically. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.History

variable {d r : ℝ} {x y : Seq} {F : Seq → ℝ}

def prepend (h : ℝ) (F : Seq → ℝ) (x : Seq) : Seq
  | 0 => h
  | i+1 => F (drop i x)

theorem backward {h : ℝ} (hh : |h| ≤ d) (hz : F 0 = 0)
    (hl : ∀ {x y r}, Box d x → Box d y → Near r x y → |F x - F y| ≤ r/2) :
    ∃ x : Seq, x 0 = h ∧ (∀ i, x (i+1) = F (drop i x)) ∧
      ∀ n, Box (d*(1/2)^n) (drop n x) := by
  have hd := (abs_nonneg _).trans hh
  have h₀ {r : ℝ} (x : Seq) (hx : Box d x) (hr : Box r x) : |F x| ≤ r/2 := by
    simpa [hz] using hl hx (Box.zero hd) hr.near_zero
  have hm {x : Seq} (hx : Box d x) : Box d (prepend h F x) := by
    rintro (_|i)
    · exact hh
    · exact (h₀ _ (hx.drop_any i) (hx.drop_any i)).trans (half_le_self hd)
  have hc {x y : Seq} {r : ℝ} (hx : Box d x) (hy : Box d y) (hr : Near r x y) :
      Near (r/2) (prepend h F x) (prepend h F y) := by
    rintro (_|i)
    · simp only [prepend,sub_self,abs_zero]; exact div_nonneg hr.nonneg (by norm_num)
    · exact hl (hx.drop_any i) (hy.drop_any i) (hr.drop_any i)
  obtain ⟨x,hx,he⟩ := box_fixed hd hm hc
  have h₁ (i : ℕ) : x (i+1) = F (drop i x) := (congrFun he _).symm
  refine ⟨x,(congrFun he 0).symm,h₁,?_⟩
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    intro i
    rw [drop,show n+1+i = n+i+1 by omega,h₁,pow_succ,← mul_assoc,← div_eq_mul_one_div]
    apply h₀ _ (hx.drop_any _)
    rw [← drop_drop]
    exact ih.drop_any i

def residual (m q : Seq → ℝ) (x : Seq) := (m x - m 0) - q x * (m (drop 1 x) - m 0)

structure Invertible (m q : Seq → ℝ) (d A : ℝ) : Prop where
  scale : 0 < d
  gain : 0 < A
  bounded : ∃ C, ∀ x, Box d x → |m x - m 0| ≤ C
  memory : ∃ c ∈ Ico (0:ℝ) 1, ∀ x, Box d x → |q x| ≤ c
  error : ∀ {x y r}, Box d x → Box d y → Near r x y →
    |residual m q x - residual m q y + A*(x 1 - y 1)| ≤ A*(r/2)

namespace Invertible
variable {m q : Seq → ℝ} {A : ℝ} (H : Invertible m q d A)
include H

theorem remove_memory (hx : Box d x)
    (he : ∀ n, residual m q (drop n x) = 0) (n : ℕ) : m (drop n x) = m 0 := by
  obtain ⟨C,hC⟩ := H.bounded
  obtain ⟨c,hc,hq⟩ := H.memory
  have hb (j : ℕ) : ∀ n, |m (drop n x) - m 0| ≤ c^j*C := by
    induction j with
    | zero => intro n; simpa using hC _ (hx.drop_any n)
    | succ j ih =>
      intro n
      have hv := sub_eq_zero.mp (he n)
      rw [hv,abs_mul,drop_drop,pow_succ',mul_assoc]
      exact mul_le_mul (hq _ (hx.drop_any _)) (ih _) (abs_nonneg _) hc.1
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1 hc.2).mul_const C
  have hv := ge_of_tendsto' ht (fun i => hb i n)
  rw [zero_mul] at hv
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hv)

theorem solve :
    ∃ x : Seq, x 0 = d ∧ Box d x ∧ (∀ n, m (drop n x) = m 0) ∧
      ∀ n, Box (d*(1/2)^n) (drop n x) := by
  let F := fun x => x 1 + residual m q x / A
  have hz : F 0 = 0 := by simp [F,residual]
  have hl {x y : Seq} {r : ℝ} (hx : Box d x) (hy : Box d y) (hr : Near r x y) :
      |F x - F y| ≤ r/2 := by
    have ha := H.gain
    rw [show F x - F y = (residual m q x - residual m q y + A*(x 1-y 1))/A by
      unfold F; field_simp; ring, abs_div,abs_of_pos ha,div_le_iff₀ ha,mul_comm (r/2)]
    exact H.error hx hy hr
  obtain ⟨x,he,hf,hb⟩ := backward (le_of_eq (abs_of_pos H.scale)) hz hl
  have hx : Box d x := by simpa using hb 0
  refine ⟨x,he,hx,H.remove_memory hx ?_,hb⟩
  intro n
  have hh := hf n
  change x (n+1) = x (n+1) + residual m q (drop n x) / A at hh
  exact (div_eq_zero_iff.mp (by linarith : residual m q (drop n x) / A = 0)).resolve_right H.gain.ne'

end Invertible
end KineticCanards.History
