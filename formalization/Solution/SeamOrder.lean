module
public import Solution.SeamWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform propagation for a pair of linear equations with possibly different damping. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {f g d u v w z : ι → ℝ}

namespace KineticCanards

namespace Speed.Seam
variable {a b c : ℝ} {N : ι → ℝ} {D E Y Z F G : ι → ℝ → ℝ}

def Inner (l : Filter ι) (a : ℝ) := across l (fun _ => Ioo a 1)
def Whole (l : Filter ι) (a : ℝ) := across l (fun _ => Icc a 1)
def values (X : ι → ℝ → ℝ) (p : ι × ℝ) := X p.1 p.2
def width (N : ι → ℝ) (w : ι → ℝ) (p : ι × ℝ) :=
  w p.1*(√(N p.1)+drag (N p.1) p.2)
def weight (a c : ℝ) (N : ι → ℝ) (w : ι → ℝ) (p : ι × ℝ) :=
  w p.1*input a c (N p.1) p.2
def amp (a c : ℝ) (N : ι → ℝ) (w : ι → ℝ) (p : ι × ℝ) :=
  w p.1*size a c (N p.1) p.2

structure Family (l : Filter ι) (a c : ℝ) (N : ι → ℝ) (D : ι → ℝ → ℝ) : Prop where
  cp : 0 < c
  windows : ∀ᶠ i in l, Window a c (N i)
  lower : ∀ᶠ i in l, ∀ t ∈ Ioo a 1, c*drag (N i) t ≤ D i t

namespace Family
variable (S : Family l a c N D)
include S

theorem lift_force (hw : ∀ᶠ i in l, 0 ≤ w i) :
    width N w =O[Inner l a] weight a c N w := by
  apply IsBigO.by_pos
  apply across_iff.mpr
  filter_upwards [S.windows,hw] with i hi hs
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  exact ⟨mul_nonneg hs (add_nonneg hi.sp.le (hi.dr ht')),
    mul_le_mul_of_nonneg_left (hi.input_le ht') hs⟩

theorem single (hw : ∀ᶠ i in l, 0 ≤ w i) (he : ∀ᶠ i in l, Equation a (D i) (Y i) (F i))
    (hi : (fun i => Y i a) =O[l] fun i => w i*(N i)^4)
    (hf : values F =O[Inner l a] weight a c N w) :
    values Y =O[Whole l a] amp a c N w := by
  obtain ⟨A,ha,h₁⟩ := hi.positive_bound (hw.mono fun i h => mul_nonneg h (by positivity))
  have hn : ∀ᶠ p in Inner l a, 0 ≤ weight a c N w p := by
    exact across_iff.mpr ((hw.and S.windows).mono fun i h _ ht =>
      mul_nonneg h.1 (h.2.input_pos (Ioo_subset_Icc_self ht)).le)
  obtain ⟨B,hb,h₂⟩ := hf.positive_bound hn
  have := S.cp
  refine IsBigO.by_le (C := 4/c*(A+B)) (by positivity) (across_iff.mpr ?_)
  filter_upwards [S.windows,S.lower,hw,he,h₁,across_iff.mp h₂] with i hs hd hp he' hi' hf'
  intro t ht
  have hh : |Y i a| ≤ (A+B)*w i*N i^4 := by
    linarith only [hi',mul_nonneg (mul_pos hb (by norm_num : (0:ℝ)<1)).le
      (mul_nonneg hp (pow_nonneg hs.np.le 4))]
  have ha' (z : ℝ) (hz : z ∈ Ioo a 1) : |F i z| ≤ (A+B)*w i*input a c (N i) z := by
    have hv := hf' z hz
    simp only [weight,values] at hv
    linarith only [hv,mul_nonneg (mul_nonneg ha.le hp)
      (hs.input_pos (Ioo_subset_Icc_self hz)).le]
  exact (hs.controlled he' hd (by positivity) hh ha' ht).trans_eq (by unfold amp; ring)

theorem cap {X : ι → ℝ → ℝ} (hab : a < b) (hw : ∀ᶠ i in l, 0 ≤ w i)
    (h : values X =O[Whole l a] amp a c N w) :
    values X =O[Whole l b] fun p => w p.1 := by
  have hn : ∀ᶠ p in Whole l a, 0 ≤ amp a c N w p :=
    across_iff.mpr ((hw.and S.windows).mono fun _ hh _ ht => mul_nonneg hh.1 (hh.2.size_pos ht).le)
  obtain ⟨A,ha,h₁⟩ := h.positive_bound hn
  have ht : 0 ≤ decay a b c := by unfold decay; positivity
  refine IsBigO.by_le (C := A*(decay a b c + 2)) (by positivity) (across_iff.mpr ?_)
  filter_upwards [hw,S.windows,across_iff.mp h₁] with i hi hs hh
  intro t ht
  refine (hh t (Icc_subset_Icc_left hab.le ht)).trans ?_
  unfold amp
  linarith only [mul_le_mul_of_nonneg_left (hs.size_le hab ht) (mul_nonneg ha.le hi)]

end Family
end Speed.Seam
end KineticCanards
