module
public import Solution.PairFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bounds over unbounded past intervals for two linked scalar moment equations. -/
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
variable {X Y : ι → Slice} {d e : ι → ℝ} {i : ℕ}


def values (f : Signal ℝ) := {x : ℝ | ∃ i, ∃ t ∈ seg, f i t = x}
def high (f : Signal ℝ) := sSup (values f)
variable {f g c : Signal ℝ} {m n C : ℝ}

theorem high_le (h : ∀ i, ∀ t ∈ seg, f i t ≤ C) : high f ≤ C :=
  csSup_le ⟨_,0,0,by simp,rfl⟩ fun _ ⟨i,t,ht,he⟩ => he ▸ h i t ht

theorem BoundedAbove.le (H : BoundedAbove f) (i : ℕ) (ht : t ∈ seg) : f i t ≤ high f := by
  obtain ⟨M,hM⟩ := H
  exact le_csSup ⟨M,fun _ ⟨j,s,hs,he⟩ => he ▸ hM j s hs⟩ ⟨i,t,ht,rfl⟩

structure DriftIneq (c f g : Signal ℝ) (m n C : ℝ) : Prop where
  cont : Piecewise f
  glue : glued f
  bound : BoundedAbove f
  gain : ∃ a > 0, ∀ i, ∀ t ∈ middle, ∃ v, HasDerivAt (f i) (c i t*a*v) t ∧
    v ≤ -m*f i t+n*g i t+C

theorem DriftIneq.maximal (H : DriftIneq c f g m n C) (hl : Long c)
    (hg : BoundedAbove g) (hm : 0 < m) (hn : 0 ≤ n) :
    m*high f ≤ n*high g+C := by
  obtain ⟨a,ha,he⟩ := H.gain
  rw [mul_comm,← le_div_iff₀ hm]
  apply high_le
  intro i t ht
  refine past_barrier hl H.cont H.glue H.bound (mul_pos ha hm) ?_ i ht
  intro j s hs _
  obtain ⟨v,hv,hb⟩ := he j s hs
  refine ⟨a*v,by rw [← mul_assoc]; exact hv,?_⟩
  rw [neg_mul,mul_assoc,← mul_neg]
  apply mul_le_mul_of_nonneg_left _ ha.le
  have hv := mul_le_mul_of_nonneg_left (hg.le j (Ioo_subset_Icc_self hs)) hn
  rw [mul_sub,mul_div_cancel₀ _ hm.ne']
  linarith

theorem coupled_high (H : DriftIneq c f g 100 8 C)
    (G : DriftIneq c g f (1/16) (1/8) C) (hl : Long c) (hc : 0 ≤ C) :
    high f ≤ 3*C ∧ high g ≤ 22*C := by
  have hf := H.maximal hl G.bound (by norm_num) (by norm_num)
  have hg := G.maximal hl H.bound (by norm_num) (by norm_num)
  constructor <;> linarith

end KineticCanards.Response
