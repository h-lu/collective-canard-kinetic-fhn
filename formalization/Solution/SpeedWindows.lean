module
public import Solution.TurnUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Comparison windows for the turn and fold layers of the rising speed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L R κ : ℝ}

theorem barrier {F G : ℝ → ℝ} (hf : ContinuousOn F (Icc a b)) (hg : ContinuousOn G (Icc a b))
    (h₀ : F a ≤ G a) (hd : ∀ z ∈ Ico a b,
      ∃ v w, HasDerivAt F v z ∧ HasDerivAt G w z ∧ (F z = G z → v < w))
    (ht : t ∈ Icc a b) : F t ≤ G t := by
  apply image_le_of_deriv_right_lt_deriv_boundary' (f' := deriv F) (B' := deriv G)
    hf _ h₀ hg _ _ ht
  · intro z hz
    obtain ⟨v,w,hv,hw,_⟩ := hd z hz
    rw [hv.deriv]
    exact hv.hasDerivWithinAt
  · intro z hz
    obtain ⟨v,w,hv,hw,_⟩ := hd z hz
    rw [hw.deriv]
    exact hw.hasDerivWithinAt
  · intro z hz he
    obtain ⟨v,w,hv,hw,hh⟩ := hd z hz
    rw [hv.deriv,hw.deriv]
    exact hh he

def margin (L : ℝ) := (1/(8*L))^2
def layer (κ N t : ℝ) := 1/(1+κ*N*t)^2
def kernel (N t : ℝ) := 1/(√N+N*(1-t))
def gain (L R : ℝ) := 32*L^2*R

structure Scales (L R N κ : ℝ) : Prop where
  large : 2 ≤ L
  pos : 0 < R
  long : 4 ≤ N
  rate : 0 < κ
  narrow : gain L R/√N ≤ margin L
  endpt : 4 ≤ κ^2*N*R

namespace Scales
variable (S : Scales L R N κ)
include S

theorem lp : 0 < L := by linarith [S.large]
theorem np : 0 < N := by linarith [S.long]
theorem one : 1 ≤ √N := one_le_sqrt.mpr (by linarith [S.long])
theorem sq : √N ≤ N := by nlinarith [S.one,sq_sqrt S.np.le]

theorem mg : 0 < margin L := by have := S.lp; unfold margin; positivity

theorem mg_le : margin L ≤ 1 := by
  have := S.lp
  unfold margin
  field_simp
  nlinarith [S.large]

theorem mg_id : 1/(2*L^2) = 32*margin L := by
  have := S.lp
  unfold margin
  field_simp
  ring

theorem gp : 0 < gain L R := by
  have := S.lp
  have := S.pos
  unfold gain
  positivity

theorem g_le : gain L R ≤ margin L*√N := (div_le_iff₀ (sqrt_pos.mpr S.np)).mp S.narrow

theorem mass : 0 < margin L*N := mul_pos S.mg S.np

theorem layer_bounds (ht : t ∈ seg) : layer κ N t ∈ Ioc (0:ℝ) 1 := by
  have h : 1 ≤ 1+κ*N*t := le_add_of_nonneg_right
    (mul_nonneg (mul_pos S.rate S.np).le ht.1)
  have hh : 1 ≤ (1+κ*N*t)^2 := one_le_pow₀ h
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le hh),
    (div_le_iff₀ (zero_lt_one.trans_le hh)).mpr (by linarith)⟩

theorem layer_late (ht : 1/2 ≤ t) : N*layer κ N t ≤ R := by
  have h₀ := S.rate
  have hn := S.np
  have hp := S.pos
  have hh : κ*N ≤ 2*(1+κ*N*t) := by
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ κ*N by positivity)]
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) hp.le
  unfold layer
  have ht' : 0 < t := by linarith
  field_simp
  linarith [mul_le_mul_of_nonneg_right S.endpt hn.le]

theorem den (ht : t ∈ seg) : √N ≤ √N+N*(1-t) :=
  le_add_of_nonneg_right (mul_nonneg S.np.le (sub_nonneg.mpr ht.2))

theorem den_pos (ht : t ∈ seg) : 0 < √N+N*(1-t) := (sqrt_pos.mpr S.np).trans_le (S.den ht)

theorem kernel_range (ht : t ∈ seg) : gain L R*kernel N t ∈ Ioc (0:ℝ) (margin L) := by
  unfold kernel
  rw [mul_one_div]
  exact ⟨div_pos S.gp (S.den_pos ht),(div_le_iff₀ (S.den_pos ht)).mpr
    (S.g_le.trans (mul_le_mul_of_nonneg_left (S.den ht) S.mg.le))⟩

theorem kernel_deriv (ht : t ∈ seg) :
    HasDerivAt (kernel N) (N*kernel N t^2) t := by
  have hh := S.den_pos ht
  convert! (hasDerivAt_const t (1:ℝ)).div
    ((((hasDerivAt_id' t).const_sub 1).const_mul N).const_add (√N)) hh.ne'
    using 1
  unfold kernel
  rw [div_pow]
  ring

end Scales
end KineticCanards.Speed
