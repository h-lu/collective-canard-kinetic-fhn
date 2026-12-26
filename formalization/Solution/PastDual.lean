module
public import Solution.TestActions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Comparison with a time-varying weight on a past of closed pieces. -/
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


structure Weight (c w : Signal ℝ) : Prop where
  long : Long w
  glue : glued w
  cont : Piecewise w
  rate : ∀ i, ∀ t ∈ middle, ∃ v, HasDerivAt (w i) v t ∧ |v| ≤ 60*c i t*w i t

variable {c w y : Signal ℝ} {i : ℕ} {S R A : ℝ}

theorem Long.pos (H : Long c) (i : ℕ) (ht : t ∈ seg) : 0 < c i t := by
  obtain ⟨_,hp,he⟩ := H
  exact hp.trans_le (he i t ht)

theorem Weight.pos (H : Weight c w) (i : ℕ) (ht : t ∈ seg) : 0 < w i t := Long.pos H.long i ht

def reduce (h S A : ℝ) := discount h*S + tick h*(60*S+A)

theorem reduce_nonneg (hh : Short h) (hs : 0 ≤ S) (ha : 0 ≤ A) : 0 ≤ reduce h S A := by
  have hp := tick_pos hh
  have he : 0 ≤ discount h := by linarith [discount_pos hh]
  unfold reduce; positivity

theorem Weight.reduce_bound (W : Weight c w) (hc : Long c) (hh : Short h)
    (hs : 0 ≤ S) (ha : 0 ≤ A) (hy : Piecewise y) (hg : glued y)
    (hb : BoundedAbove y) (hsup : ∀ i, ∀ t ∈ seg, y i t ≤ S*w i t)
    (he : ∀ i, ∀ t ∈ middle, ∃ v, HasDerivAt (y i) (c i t*v) t ∧
      y i t+tick h*v ≤ (discount h*S+tick h*A)*w i t) :
    ∀ i, ∀ t ∈ seg, y i t ≤ reduce h S A*w i t := by
  intro i t ht
  rcases le_total S (reduce h S A) with hj|hj
  · exact (hsup i t ht).trans (mul_le_mul_of_nonneg_right hj (W.pos _ ht).le)
  let z := fun i t => y i t-reduce h S A*w i t
  have hz : Piecewise z := fun i => (hy i).sub (continuousOn_const.mul (W.cont i))
  have hu : glued z := fun i => by simp only [z,hg i,W.glue i]
  have hd := reduce_nonneg hh hs ha
  have hm : BoundedAbove z := by
    obtain ⟨M,hM⟩ := hb
    exact ⟨M,fun i t ht => (sub_le_self _ (mul_nonneg hd (W.pos i ht).le)).trans (hM i t ht)⟩
  have hp := tick_pos hh
  apply sub_nonpos.mp
  change z i t ≤ 0
  refine past_barrier hc hz hu hm (inv_pos.mpr hp) ?_ i ht
  intro j s hj' _
  have hu := Ioo_subset_Icc_self hj'
  have hk := Long.pos hc j hu
  have hw := W.pos j hu
  obtain ⟨v,hv,hl⟩ := he j s hj'
  obtain ⟨a,hd',hm'⟩ := W.rate j s hj'
  have h₁ : -(60*w j s) ≤ a/c j s := (le_div_iff₀ hk).mpr (by linarith [(abs_le.mp hm').1])
  refine ⟨v-reduce h S A*(a/c j s),(hv.sub (hd'.const_mul _)).congr_deriv ?_,?_⟩
  · field_simp
  rw [sub_zero,neg_mul,← mul_neg,le_inv_mul_iff₀ hp]
  have hp' : -(reduce h S A*(a/c j s)) ≤ 60*S*w j s := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hd,mul_le_mul_of_nonneg_right hj hw.le]
  unfold z
  linarith only [hl,mul_le_mul_of_nonneg_left hp' hp.le,
    congrArg (fun x => x*w j s) (show reduce h S A = discount h*S+tick h*(60*S+A) from rfl)]

end Tests
end KineticCanards.Response
