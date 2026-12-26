module
public import Solution.ScalarWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Location of the exact root and its separation from a second root. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Branch
variable {K b Rm a ε D E R S c C d M η : ℝ}

open scoped Classical in
def root (K b a ε d : ℝ) (f : ℝ → ℝ) :=
  if h : ∃ D ∈ slab K b d ε, fit K b a ε f D = 0 then h.choose else 0

def floorRatio (K b : ℝ) := min 1 (lower K b)
def ceilRatio (K b : ℝ) := max 1 (upper K b)

theorem floorRatio_pos (hb : 0 < b) (hp : 0 < β K b) : 0 < floorRatio K b :=
  lt_min zero_lt_one (lower_pos hb hp)

theorem ceilRatio_pos (K b : ℝ) : 0 < ceilRatio K b := zero_lt_one.trans_le (le_max_left _ _)

structure Located (K b ε D s : ℝ) : Prop where
  strict : s < D
  loc : bounds (lower K b) (upper K b) (D-s) ε
  size : bounds (floorRatio K b) (ceilRatio K b) D (s+ε)

theorem locate {s : ℝ} (hs : 0 ≤ s) (hp : 0 < β K b) (he : 0 < ε)
    (hx : 0 < D-s) (hu : center b/2*ε ≤ 2*β K b*(D-s))
    (hl : β K b/2*(D-s) ≤ 2*center b*ε) : Located K b ε D s := by
  have h₁ : lower K b * ε ≤ D-s := by
    unfold lower
    field_simp
    linarith
  have h₂ : D-s ≤ upper K b * ε := by
    unfold upper
    field_simp
    linarith
  refine ⟨sub_pos.mp hx,⟨h₁,h₂⟩,?_⟩
  constructor
  · unfold floorRatio
    rw [mul_add]
    linarith [mul_le_mul_of_nonneg_right (min_le_left 1 (lower K b)) hs,
      mul_le_mul_of_nonneg_right (min_le_right 1 (lower K b)) he.le]
  · unfold ceilRatio
    rw [mul_add]
    linarith [mul_le_mul_of_nonneg_right (le_max_left 1 (upper K b)) hs,
      mul_le_mul_of_nonneg_right (le_max_right 1 (upper K b)) he.le]

namespace Scalar
variable {f g : ℝ → ℝ} (h : Scalar K b a ε d C f)
include h

theorem spec : root K b a ε d f ∈ slab K b d ε ∧ fit K b a ε f (root K b a ε d f) = 0 := by
  have he := h.root_unique.exists
  rw [root,dite_eq_left he]
  exact he.choose_spec

theorem location {s : ℝ} (hs : s ∈ Icc 0 d) (ha : Tilt.offset K b s = a) :
    Located K b ε (root K b a ε d f) s := by
  let D := root K b a ε d f
  have hd := Ioc_subset_Icc_self (h.domain h.spec.1)
  have he := h.spec.2
  change Tilt.offset K b D - a - ε*f D = 0 at he
  obtain ⟨h1,h2⟩ := h.speed D h.spec.1
  have ht := mul_le_mul_of_nonneg_left h1 h.pos.le
  have hp := h.beta
  have hlt : s < D := by
    by_contra! hn
    have hh := (Slope.mono h.offsets (by positivity)).monotoneOn hd hs hn
    change Tilt.offset K b D ≤ _ at hh
    linarith [mul_pos h.pos (half_pos (center_pos h.recov))]
  obtain ⟨hu,hl⟩ := h.offsets s hs D hd hlt
  exact locate hs.1 hp h.pos (sub_pos.mpr hlt)
    (by linarith) (by linarith [mul_le_mul_of_nonneg_left h2 h.pos.le])

theorem compare (h' : Scalar K b a ε d C g)
    (hh : g (root K b a ε d f) < f (root K b a ε d f)) :
    let D := root K b a ε d f
    let E := root K b a ε d g
    E < D ∧ bounds (β K b/4) (3*β K b) (ε*(f D - g D)) (D-E) := by
  intro D E
  have he : fit K b a ε g D - fit K b a ε g E = ε*(f D - g D) := by
    have h₀ : fit K b a ε f D = 0 := h.spec.2
    rw [show fit K b a ε g E = 0 from h'.spec.2]
    unfold fit at *
    linarith
  have hip := h.beta
  have hl : E < D := by
    by_contra! hn
    exact (mul_pos h.pos (sub_pos.mpr hh)).not_ge (he ▸
      sub_nonpos.mpr ((h'.increasing.mono (by positivity)).monotoneOn h.spec.1 h'.spec.1 hn))
  exact ⟨hl,he ▸ h'.increasing E h'.spec.1 D h.spec.1 hl⟩

end Scalar
end KineticCanards.Branch
