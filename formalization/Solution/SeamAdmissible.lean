module
public import Solution.SeamGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform bounds above and below for the gain of a side of the matching equation. -/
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

variable {r : ι → ℝ}

def rate (N r : ι → ℝ) (p : ι × ℝ) := r p.1*√(N p.1)
def coefficient (a : ℝ) (D F : ι → ℝ → ℝ) (i : ι) := integrate a (D i) (F i) 1

structure Side (l : Filter ι) (a c : ℝ) (N r : ι → ℝ) (D F : ι → ℝ → ℝ) : Prop where
  family : Family l a c N D
  data : ∀ᶠ i in l, ContinuousOn (D i) (Icc a 1) ∧ ContinuousOn (F i) (Icc a 1)
  positive : ∀ᶠ i in l, 0 < r i
  upper : values D =O[Inner l a] friction N
  floor : ∃ C > 0, ∀ᶠ i in l, ∀ t ∈ Ioo a 1, C*(r i*√(N i)) ≤ F i t

namespace Side
variable (P : Side l a c N r D F)
include P

theorem lower : ∃ C > 0, ∀ᶠ i in l, C*r i ≤ coefficient a D F i := by
  have hs : ∀ᶠ p in Inner l a, 0 ≤ friction N p :=
    across_iff.mpr (P.family.windows.mono fun _ hi _ ht => hi.dr (Ioo_subset_Icc_self ht))
  obtain ⟨L,hl,hu⟩ := P.upper.positive_bound hs
  obtain ⟨B,hb,hF⟩ := P.floor
  refine ⟨B/(1+L),by positivity,?_⟩
  filter_upwards [P.family.windows,P.data,P.positive,across_iff.mp hu,hF,P.family.lower]
    with i h hi hr hd hf hD
  have hh := h.sp
  have he : ∀ t ∈ Ioo a 1, D i t ∈ Icc 0 (L*drag (N i) t) := fun t ht =>
    ⟨(mul_nonneg h.pos.le (h.dr (Ioo_subset_Icc_self ht))).trans (hD t ht),
      (le_abs_self _).trans (hd t ht)⟩
  refine le_trans ?_ (gain_lower h hl (by positivity) hi.1 hi.2 he hf)
  exact le_of_eq (by field_simp)

theorem pos : ∀ᶠ i in l, 0 < coefficient a D F i := by
  obtain ⟨C,hc,h₁⟩ := P.lower
  exact (P.positive.and h₁).mono fun _ hi => (mul_pos hc hi.1).trans_le hi.2

theorem away : r =O[l] coefficient a D F := by
  obtain ⟨C,hc,h₁⟩ := P.lower
  refine IsBigO.by_le (C := 1/C) (by positivity) ?_
  filter_upwards [h₁,P.positive] with i hi hr
  rw [abs_of_pos hr,one_div,le_inv_mul_iff₀ hc]
  exact hi

theorem equation : ∀ᶠ i in l, Equation a (D i) (integrate a (D i) (F i)) (F i) :=
  (P.family.windows.and P.data).mono fun _ hi => integrate_eq hi.1.right.le hi.2.1 hi.2.2

theorem rate_le : rate N r =O[Inner l a] width N r := by
  apply IsBigO.by_pos
  apply across_iff.mpr
  filter_upwards [P.family.windows,P.positive] with i h hr
  exact fun t ht => ⟨mul_nonneg hr.le h.sp.le,
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (h.dr (Ioo_subset_Icc_self ht))) hr.le⟩

theorem twin (Q : Side l a c N r E G) (ha : a < 1) (hd : ∀ᶠ i in l, 0 ≤ d i)
    (hD : Twin (Inner l a) (fun p => d p.1) (values D) (values E) (friction N))
    (hF : Twin (Inner l a) (fun p => d p.1) (values F) (values G) (rate N r)) :
    Twin l d (coefficient a D F) (coefficient a E G) r := by
  refine terminal le_rfl (P.family.twin Q.family ha hd
    (P.positive.mono fun _ hi => hi.le) hD.diff P.equation Q.equation ?_ (hF.trans P.rate_le))
  simp only [integrate_zero]
  exact Twin.zero

end Side
end Speed.Seam
end KineticCanards
