module
public import Solution.LagStart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Damping on a subinterval of every fourth piece bounds all partial excursions. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Tests
variable {X Y : ι → Slice} {φ ψ : ι → ℝ → ℝ} {f g : ℝ → ℝ}
variable {A B C : ι → Action} {d e w z : ι → ℝ}

variable {M N P Q : Zone ι → Action} {W : Zone ι → ℝ} {p : Zone ι}


variable {F₁ : Signal ℝ} {a D A B : ℝ}

theorem upper_slope {f : ℝ → ℝ} (hf : ContinuousOn f seg)
    {x y : ℝ} (hx : x ∈ seg) (hy : y ∈ seg) (h : x ≤ y)
    (hg : ∀ t ∈ Ioo x y, ∃ v, HasDerivAt f v t ∧ v ≤ A) :
    f y ≤ f x+(y-x)*A := by
  refine Speed.compare (hf.mono (Icc_subset_Icc hx.1 hy.2))
    (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul continuousOn_const))
    (by simp) ?_ (right_mem_Icc.mpr h)
  intro t ht _
  obtain ⟨v,hv,he⟩ := hg t ht
  exact ⟨_,_,hv,(((hasDerivAt_id' t).sub_const x).mul_const A).const_add _,by simpa using he⟩

structure Drain (F : Signal ℝ) (a A : ℝ) : Prop where
  pos : 0 < a
  load : 0 ≤ A
  cont : Piecewise F
  glue : glued F
  bound : BoundedAbove F
  flow : ∀ i, ∀ t ∈ middle, ∃ v, HasDerivAt (F i) v t ∧ v ≤ A ∧
    (i % 4 = 0 → t < 1/2 → v ≤ A-a*F i t)

namespace Drain
variable (H : Drain F₁ a A)
include H

theorem partial_bound (i : ℕ) {x y : ℝ} (hx : x ∈ seg) (hy : y ∈ seg) (h : x ≤ y) :
    F₁ i y ≤ F₁ i x+A := by
  have hh : ∀ t ∈ Ioo x y, ∃ v, HasDerivAt (F₁ i) v t ∧ v ≤ A := by
    intro t ht
    obtain ⟨v,hv,h₁,_⟩ := H.flow i t ⟨hx.1.trans_lt ht.1,ht.2.trans_le hy.2⟩
    exact ⟨v,hv,h₁⟩
  exact (upper_slope (H.cont i) hx hy h hh).trans
    (add_le_add le_rfl (mul_le_of_le_one_left H.load (by linarith [hx.1,hy.2])))

theorem endpoint (i : ℕ) (hi : i % 4 = 0) :
    F₁ i 1*(1+a/2) ≤ high F₁+(2+a/2)*A := by
  have h₀ : (0:ℝ) ∈ seg := by simp
  have h₁ : (1:ℝ) ∈ seg := by simp
  have hh : (1/2:ℝ) ∈ seg := by constructor <;> norm_num
  have hg : ∀ s ∈ Ioo (0:ℝ) (1/2), ∃ v, HasDerivAt (F₁ i) v s ∧
      v ≤ A-a*(F₁ i 1-A) := by
    intro s hs
    have ht : s ∈ middle := ⟨hs.1,by linarith [hs.2]⟩
    obtain ⟨v,hv,_,hd⟩ := H.flow i s ht
    have he := H.partial_bound i (Ioo_subset_Icc_self ht) h₁ ht.2.le
    exact ⟨v,hv,(hd hi hs.2).trans (by nlinarith [H.pos])⟩
  linarith only [upper_slope (H.cont i) h₀ hh hh.1 hg,H.partial_bound i hh h₁ hh.2,
    H.bound.le i h₀,H.load]

theorem back (n i : ℕ) (ht : t ∈ seg) :
    F₁ i t ≤ F₁ (i+n+1) 1+((n:ℝ)+1)*A := by
  induction n generalizing i t with
  | zero => simpa [H.glue i] using H.partial_bound i (by simp : (0:ℝ) ∈ seg) ht ht.1
  | succ n ih =>
    have he := H.partial_bound i (by simp : (0:ℝ) ∈ seg) ht ht.1
    rw [← H.glue i] at he
    rw [show i+n.succ+1 = i+1+n+1 by omega]
    push_cast
    linarith [ih (i+1) (by simp : (1:ℝ) ∈ seg)]

theorem bound_high : a*high F₁ ≤ (12+5*a)*A := by
  have ha := H.pos
  have hp : 0 < 1+a/2 := by positivity
  have h : high F₁ ≤ (high F₁+(2+a/2)*A)/(1+a/2)+4*A := by
    apply high_le
    intro i s hs
    let n := 3-i%4
    have hj := H.endpoint (i+n+1) (by unfold n; omega)
    have hn : (n:ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by unfold n; omega)
    exact (H.back n i hs).trans (add_le_add ((le_div_iff₀ hp).mpr hj)
      (mul_le_mul_of_nonneg_right (by linarith) H.load))
  have he := (le_div_iff₀ hp).mp (sub_le_iff_le_add.mpr h)
  linarith

end Drain
end KineticCanards.Response
