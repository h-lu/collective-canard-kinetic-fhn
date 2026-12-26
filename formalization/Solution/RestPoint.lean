module
public import Solution.Dissipation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A simultaneous location estimate for the rest points in (1.11) and the
isolated system. The coefficient c may range over all of [0,1].
-/

@[expose] public section
noncomputable section
open Set

namespace KineticCanards

theorem b_pos {K b : ℝ} (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b) : 0 < b := by
  have h : 1 / K < (1 : ℝ) / 2 := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    linarith
  linarith

theorem beta_pos {K b : ℝ} (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b) : 0 < β K b := by
  have hk : 0 < K := by linarith
  rw [β, show (b - 1 / 2) / K + 1 / K ^ 2 = (b - 1 / 2 + 1 / K) / K by
    ring]
  exact div_pos (by linarith) hk

namespace Planar

/-- At voltage −p, y = −cp + p³/3. -/
def rest (c p : ℝ) : Plane := !₂[-p, -c * p + p ^ 3 / 3]

def offset (b c p : ℝ) := (1 - b * c) * p + b * p ^ 3 / 3

@[simp] theorem rest_voltage (c p : ℝ) : rest c p 0 = -p := rfl

@[simp] theorem rest_recovery (c p : ℝ) : rest c p 1 = -c * p + p ^ 3 / 3 := rfl

theorem rest_eq (b c p ε : ℝ) : field c b (offset b c p) ε (rest c p) = 0 := by
  ext i
  fin_cases i <;> simp [offset] <;> ring_nf
  simp

theorem folded_offset_le {b c : ℝ} (hb : 0 < b) (hb' : b < 1 / 2)
    (hc : c ∈ Icc (0 : ℝ) 1) : offset b c (Real.sqrt c) ≤ a₀ b := by
  let r := Real.sqrt c
  have hr : 0 ≤ r := Real.sqrt_nonneg c
  have hr' : r ≤ 1 := Real.sqrt_le_one.mpr hc.2
  have hsq : r ^ 2 = c := Real.sq_sqrt hc.1
  have h : b * (r ^ 2 + r + 1) ≤ b * 3 := by
    exact mul_le_mul_of_nonneg_left (by linarith [hc.2]) hb.le
  have hp : 0 ≤ (1 - r) * (1 - 2 * b * (r ^ 2 + r + 1) / 3) :=
    mul_nonneg (by linarith) (by linarith)
  change offset b c r ≤ _
  rw [← hsq]
  unfold offset a₀
  linarith

/-- This margin is independent of both the diffusivity and the recovery rate. -/
theorem rest_location {b c a : ℝ} (hb : 0 < b) (hb' : b < 1 / 2)
    (hc : c ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (a₀ b) (a₀ b + 1 / 8)) :
    ∃ p : ℝ, 0 < p ∧ c ≤ p ^ 2 ∧ b * p ^ 2 < 1 ∧ offset b c p = a := by
  have hlo := (folded_offset_le hb hb' hc).trans ha.1
  have hhi : a ≤ offset b c (5 / 4) := by
    have hbc := mul_le_mul_of_nonneg_left hc.2 hb.le
    have ha' := ha.2
    unfold offset
    unfold a₀ at ha'
    linarith
  have hle : Real.sqrt c ≤ 5 / 4 := by linarith [Real.sqrt_le_one.mpr hc.2]
  have ho : Continuous (offset b c) := by unfold offset; fun_prop
  obtain ⟨p, hp, he⟩ := intermediate_value_Icc hle ho.continuousOn (mem_Icc.mpr ⟨hlo,hhi⟩)
  have hp₀ := (Real.sqrt_nonneg c).trans hp.1
  have hp₁ : 0 < p := by
    apply lt_of_le_of_ne hp₀
    intro hz
    have ha' := ha.1
    unfold a₀ at ha'
    rw [← hz] at he
    simp [offset] at he
    linarith
  refine ⟨p, hp₁, ?_, ?_, he⟩
  · exact (Real.sq_sqrt hc.1).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hp.1 2)
  · have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp₀ hp.2 2) hb.le
    linarith

end Planar
end KineticCanards
