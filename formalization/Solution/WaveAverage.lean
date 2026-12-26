module
public import Solution.WaveEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! An integrated coercivity estimate. The voltage frequency can vanish
once during the interval. The lower bound uses the full covector. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

def primitive (ξ η s : ℝ) := ξ^2*s - ξ*η*s^2 + η^2/3*s^3

theorem primitive_deriv (ξ η s : ℝ) :
    HasDerivAt (primitive ξ η) ((ξ - η*s)^2) s := by
  have hi := hasDerivAt_id' s
  unfold primitive
  convert ((hi.const_mul (ξ^2)).sub ((hi.pow 2).const_mul (ξ*η))).add
    ((hi.pow 3).const_mul (η^2/3)) using 1
  ring

theorem coercive {h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (ξ η : ℝ) :
    h^3 * (ξ^2 + η^2) / 16 ≤ -primitive ξ η (-h) := by
  have h₀ := hh.1
  have h₁ : 0 ≤ 1-h^2 := by nlinarith [hh.2]
  unfold primitive
  linear_combination
    (h / 240) * sq_nonneg (15*ξ+8*η*h) +
    (h / 240) * sq_nonneg (η*h) + (h*ξ^2/16) * h₁

theorem plane_coercive {z h : ℝ} (hh : h ∈ Icc (0:ℝ) 1) (hz : h*z^2 = 1)
    {k : Plane} (hk : z^4 ≤ ‖k‖) :
    z^2/16 ≤ -primitive (k 0) (k 1) (-h) := by
  apply le_trans _ (coercive hh (k 0) (k 1))
  rw [← point_norm_sq,point_eta]
  have ha : z^2 = h^3*(z^4)^2 := by
    calc
      _ = (h*z^2)^3*z^2 := by rw [hz]; ring
      _ = _ := by ring
  have h₀ := hh.1
  rw [ha]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk 2)
      (by positivity)) (by norm_num)

theorem energy_comparison {h C ξ η q : ℝ} {E : ℝ → ℝ}
    (he : ∀ s ∈ Icc (-h) (0:ℝ), ∃ v, HasDerivAt E v s ∧ v ≤ C - q*(ξ - η*s)^2) :
    ∀ s ∈ Icc (-h) (0:ℝ), E 0 ≤ E s - C*s + q*primitive ξ η s := by
  let F := fun s => E s - C*s + q*primitive ξ η s
  have hd (s : ℝ) (hs : s ∈ Icc (-h) (0:ℝ)) : ∃ v, HasDerivAt F v s ∧ v ≤ 0 := by
    obtain ⟨v,hv,hle⟩ := he s hs
    refine ⟨_,(hv.sub ((hasDerivAt_id' s).const_mul C)).add
      ((primitive_deriv ξ η s).const_mul q),?_⟩
    linarith
  have ha : AntitoneOn F (Icc (-h) 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs => (hd s hs).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨v,hv,hle⟩ := hd s (interior_subset hs)
      exact hv.deriv.symm ▸ hle
  intro s hs
  have h0 : F 0 = E 0 := by simp [F,primitive]
  rw [← h0]
  exact ha hs ⟨hs.1.trans hs.2,le_rfl⟩ hs.2

theorem energy_gain {h C d ξ η z B : ℝ} {E : ℝ → ℝ}
    (hh : h ∈ Icc (0:ℝ) 1) (hz : h*z^2 = 1)
    (hp : z^2/16 ≤ -primitive ξ η (-h)) (hC : 0 ≤ C) (hd : 0 < d)
    (hb : E (-h) ≤ B) (hn : ∀ s, 0 ≤ E s)
    (he : ∀ s ∈ Icc (-h) (0:ℝ), ∃ v, HasDerivAt E v s ∧ v ≤ C - d*(ξ - η*s)^2*E s) :
    z^2 * E 0 ≤ C + 16*(B+C)/d := by
  have hw := energy_comparison (h := h) (q := 0) (E := E) (C := C) (ξ := ξ) (η := η)
    (fun s hs => by
      obtain ⟨v,hv,hle⟩ := he s hs
      exact ⟨v,hv,hle.trans (by rw [zero_mul,sub_zero]; exact sub_le_self _ (mul_nonneg (by positivity) (hn _)))⟩)
  let L := E 0 - C*h
  have hl (s : ℝ) (hs : s ∈ Icc (-h) (0:ℝ)) : L ≤ E s := by
    have hh' := hw s hs
    rw [zero_mul] at hh'
    unfold L
    linarith [mul_le_mul_of_nonneg_left hs.1 hC]
  have h0 : -h ∈ Icc (-h) (0:ℝ) := ⟨le_rfl,neg_nonpos.mpr hh.1⟩
  have hb' := (hn (-h)).trans hb
  by_cases hL : L ≤ 0
  · have h₁ := mul_le_mul_of_nonneg_left hL (sq_nonneg z)
    unfold L at h₁
    linarith [congrArg (fun v => C*v) hz,show 0 ≤ 16*(B+C)/d by positivity]
  have ha := energy_comparison (h := h) (q := d*L) (E := E) (C := C) (ξ := ξ) (η := η)
    (fun s hs => by
      obtain ⟨v,hv,hle⟩ := he s hs
      exact ⟨v,hv,hle.trans (by linarith [mul_le_mul_of_nonneg_left (hl s hs) (show 0 ≤ d*(ξ-η*s)^2 by positivity)])⟩) _ h0
  have hl' : 0 ≤ L := le_of_not_ge hL
  have hx : d*L*(z^2/16) ≤ B+C := by
    linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ d*L by positivity),hn 0,
      mul_le_mul_of_nonneg_left hh.2 hC]
  unfold L at hx
  rw [← sub_le_iff_le_add',le_div_iff₀ hd]
  linarith [congrArg (fun v => d*C*v) hz]

end KineticCanards.Transform
