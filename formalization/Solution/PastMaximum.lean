module
public import Solution.CenteredEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A maximum principle on a past of closed pieces, with a common lower clock bound. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}


def BoundedAbove (f : Signal ℝ) := ∃ M, ∀ i, ∀ s ∈ seg, f i s ≤ M
def Long (c : Signal ℝ) := ∃ m > 0, ∀ i, ∀ s ∈ seg, m ≤ c i s

variable {F : Signal ℝ} {a d s m : ℝ}

theorem retreat {f : ℝ → ℝ} (hf : ContinuousOn f seg) (hm : 0 < m)
    (hd : ∀ t ∈ middle, a < f t → ∃ v, HasDerivAt f v t ∧ v ≤ -m)
    (hs : s ∈ seg) (ha : a < f s) : f s+m*s ≤ f 0 := by
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 s) : a < f t := by
    by_contra! hh
    apply ha.not_ge
    refine Speed.compare (hf.mono (Icc_subset_Icc ht.1 hs.2)) continuousOn_const hh
      (fun u hu he => ?_) (right_mem_Icc.mpr ht.2)
    obtain ⟨v,hv,hh⟩ := hd u ⟨ht.1.trans_lt hu.1,hu.2.trans_le hs.2⟩ he
    exact ⟨_,_,hv,hasDerivAt_const _ _,by linarith⟩
  have h₂ : f s ≤ f 0-m*s := by
    refine Speed.compare (hf.mono (Icc_subset_Icc_right hs.2))
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      (by simp : f 0 ≤ f 0-m*0) (fun u hu _ => ?_) (right_mem_Icc.mpr hs.1)
    obtain ⟨v,hv,hh⟩ := hd u ⟨hu.1,hu.2.trans_le hs.2⟩ (h₁ u (Ioo_subset_Icc_self hu))
    exact ⟨_,_,hv,((hasDerivAt_id' u).const_mul m).const_sub _,by simpa using hh⟩
  linarith

theorem past_max (hc : Piecewise F) (hg : glued F) (hb : BoundedAbove F)
    (hd : ∀ e > a, ∃ m > 0, ∀ i, ∀ s ∈ middle, e < F i s →
      ∃ v, HasDerivAt (F i) v s ∧ v ≤ -m) (i : ℕ) (hs : s ∈ seg) : F i s ≤ a := by
  by_contra! hh
  obtain ⟨e,he,he'⟩ := exists_between hh
  obtain ⟨m,hm,hd⟩ := hd e he
  have h₀ : e < F i 0 := by linarith [retreat (hc i) hm (hd i) hs he',mul_nonneg hm.le hs.1]
  have h (n : ℕ) : e + m*n < F (i+n) 0 := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      rw [← hg] at ih
      have hh := retreat (hc _) hm (hd (i+n+1)) (by simp : (1:ℝ) ∈ seg)
        (show e < F (i+n+1) 1 by linarith [mul_nonneg hm.le (Nat.cast_nonneg (α := ℝ) n)])
      push_cast
      rw [← Nat.add_assoc]
      linarith
  obtain ⟨M,hM⟩ := hb
  obtain ⟨n,hn⟩ := exists_nat_gt ((M-e)/m)
  rw [div_lt_iff₀ hm] at hn
  linarith [h n,hM (i+n) 0 (by simp)]

theorem past_barrier {c : Signal ℝ} (hl : Long c) (hc : Piecewise F) (hg : glued F)
    (hb : BoundedAbove F) (hd : 0 < d)
    (he : ∀ i, ∀ s ∈ middle, a < F i s →
      ∃ v, HasDerivAt (F i) (c i s*v) s ∧ v ≤ -d*(F i s-a))
    (i : ℕ) (hs : s ∈ seg) : F i s ≤ a := by
  obtain ⟨m,hm,hl⟩ := hl
  refine past_max hc hg hb (fun z hz => ⟨m*d*(z-a),by have := sub_pos.mpr hz; positivity,?_⟩) i hs
  intro k t ht ht'
  obtain ⟨v,hv,hu⟩ := he k t ht (hz.trans ht')
  have hc := hl k t (Ioo_subset_Icc_self ht)
  exact ⟨_,hv,by linarith [mul_le_mul_of_nonneg_left hu (hm.le.trans hc),
    mul_le_mul_of_nonneg_left (show z-a ≤ F k t-a by linarith) (mul_pos hm hd).le,
    mul_le_mul_of_nonneg_right hc (mul_nonneg hd.le (sub_nonneg.mpr (hz.trans ht').le))]⟩

end KineticCanards.Response
