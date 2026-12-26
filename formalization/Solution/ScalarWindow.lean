module
public import Solution.OffsetWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Monotonicity and existence for the fitted diffusivity. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Branch
variable {K b Rm a ε D E R S c C d M η : ℝ}

def slab (K b d ε : ℝ) := Icc (floor K b*ε) d

def fit (K b a ε : ℝ) (f : ℝ → ℝ) (D : ℝ) := Tilt.offset K b D - a - ε*f D

structure Scalar (K b a ε d C : ℝ) (f : ℝ → ℝ) : Prop where
  coupling : 128 ≤ K
  recov : 0 < b
  beta : 0 < β K b
  pos : 0 < ε
  size : 0 < C
  range : floor K b*ε < d
  zero : a₀ b ≤ a
  top : a + ε*(2*center b) < Tilt.offset K b d
  offsets : regular K b d
  speed : ∀ D ∈ slab K b d ε, f D ∈ Icc (center b/2) (2*center b)
  coarse : ∀ D ∈ slab K b d ε, ∀ E ∈ slab K b d ε, |f D - f E| ≤ C * |√D - √E|
  small : ε*C ≤ β K b/4 * √(floor K b*ε)

namespace Scalar
variable {f : ℝ → ℝ} (h : Scalar K b a ε d C f)
include h

theorem floor_gt : 0 < floor K b*ε := mul_pos (floor_pos h.recov h.beta) h.pos

theorem domain (hD : D ∈ slab K b d ε) : D ∈ Ioc 0 d :=
  ⟨h.floor_gt.trans_le hD.1,hD.2⟩

theorem lip (hD : D ∈ slab K b d ε) (hE : E ∈ slab K b d ε) (hle : D < E) :
    |ε*(f E - f D)| ≤ β K b/4*(E-D) := by
  have hd := (h.domain hD).1
  have he := (h.domain hE).1
  have hs := sub_nonneg.mpr (sqrt_le_sqrt hle.le)
  have hp := h.beta
  rw [abs_mul,abs_of_pos h.pos]
  apply (mul_le_mul_of_nonneg_left (h.coarse _ hE _ hD) h.pos.le).trans
  rw [abs_of_nonneg hs,← mul_assoc]
  have hi : ε*C ≤ β K b/4*(√E + √D) := by
    apply h.small.trans
    exact mul_le_mul_of_nonneg_left ((sqrt_le_sqrt hD.1).trans
      (le_add_of_nonneg_left (sqrt_nonneg _))) (by positivity)
  apply (mul_le_mul_of_nonneg_right hi hs).trans_eq
  rw [mul_assoc,← sq_sub_sq,sq_sqrt he.le,sq_sqrt hd.le]

theorem increasing : Slope (fit K b a ε f) (slab K b d ε) (β K b/4) (3*β K b) := by
  intro D hD E hE hDE
  have ho := h.offsets D (Ioc_subset_Icc_self (h.domain hD)) E
    (Ioc_subset_Icc_self (h.domain hE)) hDE
  have hs := abs_le.mp (h.lip hD hE hDE)
  have ht := mul_pos h.beta (sub_pos.mpr hDE)
  unfold fit
  exact ⟨by linarith [ho.1],by linarith [ho.2]⟩

theorem bottom : fit K b a ε f (floor K b*ε) < 0 := by
  have hs := h.offsets 0 (left_mem_Icc.mpr (h.floor_gt.le.trans h.range.le))
    _ ⟨h.floor_gt.le,h.range.le⟩ h.floor_gt
  rw [Tilt.offset_zero h.coupling,sub_zero] at hs
  have hi := mul_le_mul_of_nonneg_left (h.speed _ (left_mem_Icc.mpr h.range.le)).1 h.pos.le
  have hp := h.beta
  have he : 2*β K b * (floor K b*ε) = ε*center b/4 := by unfold floor; field_simp; ring
  unfold fit
  linarith [hs.2,h.zero,mul_pos h.pos (center_pos h.recov)]

theorem at_top : 0 < fit K b a ε f d := by
  have hi := mul_le_mul_of_nonneg_left (h.speed _ (right_mem_Icc.mpr h.range.le)).2 h.pos.le
  unfold fit
  linarith [h.top]

theorem root_unique :
    ∃! D, D ∈ slab K b d ε ∧ fit K b a ε f D = 0 := by
  have hp := h.beta
  have hh := h.increasing
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc h.range.le
    (hh.cont (by positivity) (by positivity)) ⟨h.bottom.le,h.at_top.le⟩
  exact ⟨x,⟨hx,he⟩,fun y hy => (hh.mono (by positivity)).injOn hy.1 hx (hy.2.trans he.symm)⟩

end Scalar
end KineticCanards.Branch
