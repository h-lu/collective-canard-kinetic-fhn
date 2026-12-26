module
public import Solution.WindowRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two-sided width from divided differences at fixed diffusivity.
No subtraction of independently bounded location errors occurs. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Branch
variable {K b Rm a ε D E R S c C d M η : ℝ}

def lo (K b c : ℝ) := c/(3*β K b)
def hi (K b C : ℝ) := 4*C/β K b

structure Width (K b c C ε R S D E : ℝ) : Prop where
  strict : E < D
  range : bounds (lo K b c) (hi K b C) (D-E) (ε*D*(S^2-R^2))

theorem lo_pos (hp : 0 < β K b) (hc : 0 < c) : 0 < lo K b c := by unfold lo; positivity

theorem hi_pos (hp : 0 < β K b) (hc : 0 < C) : 0 < hi K b C := by unfold hi; positivity

theorem width {f g : ℝ → ℝ} {B : ℝ} (hf : Scalar K b a ε d B f)
    (hg : Scalar K b a ε d B g) (hc : 0 < c) (hr : 0 < R) (hrs : R < S)
    (hh : ∀ D ∈ slab K b d ε, bounds c C (f D - g D) (D*(S^2-R^2))) :
    Width K b c C ε R S (root K b a ε d f) (root K b a ε d g) := by
  let D := root K b a ε d f
  let E := root K b a ε d g
  have hd : 0 < D := (hf.domain hf.spec.1).1
  have hq := sub_pos.mpr (pow_lt_pow_left₀ hrs hr.le (by norm_num : (2:ℕ) ≠ 0))
  obtain ⟨h₀,h₁⟩ := hh D hf.spec.1
  have hx : g D < f D := sub_pos.mp ((mul_pos hc (mul_pos hd hq)).trans_le h₀)
  obtain ⟨he,hlo,hhi⟩ := hf.compare hg hx
  have hp := hf.beta
  refine ⟨he,?_,?_⟩
  · change lo K b c*(ε*D*(S^2-R^2)) ≤ D-E
    unfold lo
    field_simp
    linarith [mul_le_mul_of_nonneg_left h₀ hf.pos.le]
  · change D-E ≤ hi K b C*(ε*D*(S^2-R^2))
    unfold hi
    field_simp
    linarith [mul_le_mul_of_nonneg_left h₁ hf.pos.le]

namespace Width

variable (h : Width K b c C ε R S D E)
include h

theorem scale {s : ℝ} (hs : Located K b ε D s) (hp : 0 < β K b)
    (hc : 0 < c) (hC : 0 < C) (he : 0 < ε) (hr : 0 < R) (hrs : R < S) :
    bounds (lo K b c * floorRatio K b) (hi K b C * ceilRatio K b)
      ((D-E)/(S^2-R^2)) (ε*(s+ε)) := by
  have hq := sub_pos.mpr (pow_lt_pow_left₀ hrs hr.le (by norm_num : (2:ℕ) ≠ 0))
  constructor
  · rw [le_div_iff₀ hq]
    apply le_trans _ h.range.1
    linarith [mul_le_mul_of_nonneg_left hs.size.1
      (mul_pos (mul_pos (lo_pos hp hc) he) hq).le]
  · rw [div_le_iff₀ hq]
    apply h.range.2.trans
    linarith [mul_le_mul_of_nonneg_left hs.size.2
      (mul_pos (mul_pos (hi_pos hp hC) he) hq).le]

theorem dist (hp : 0 < β K b) (hC : 0 < C) (he : 0 < ε) (hd : 0 < D)
    (hrs : R < S) (hs : S < 2) :
    |D-E| ≤ 4*hi K b C*ε*D*(S-R) := by
  rw [abs_of_pos (sub_pos.mpr h.strict)]
  apply h.range.2.trans
  have hv := mul_pos (mul_pos (mul_pos (hi_pos hp hC) he) hd) (sub_pos.mpr hrs)
  linarith [mul_le_mul_of_nonneg_left (show S+R ≤ 4 by linarith) hv.le]

theorem sigma (hp : 0 < β K b) (hC : 0 < C) (he : 0 < ε) (hE : 0 < E)
    (hd : D ≤ d) (hrs : R < S) (hs : S < 2) :
    |√D - √E| ≤ 4*hi K b C*ε*√d*(S-R) := by
  have hD := hE.trans h.strict
  have hx := h.dist hp hC he hD hrs hs
  have hl := sub_pos.mpr h.strict
  rw [abs_of_pos hl] at hx
  have hg := sqrt_le_sqrt h.strict.le
  rw [abs_of_nonneg (sub_nonneg.mpr hg)]
  apply (mul_le_mul_iff_left₀ (sqrt_pos.mpr hD)).mp
  have hle := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hd)
    (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (hi_pos hp hC)) he) (sub_pos.mpr hrs)).le
  have ht := mul_le_mul_of_nonneg_right hle (sqrt_nonneg D)
  have hm := mul_nonneg (sub_nonneg.mpr hg) (sqrt_nonneg E)
  have hy := sq_sqrt hD.le
  have hv := sq_sqrt hE.le
  linarith [congrArg (fun z => 4*hi K b C*ε*z*(S-R)) hy]

end Width
end KineticCanards.Branch
