module
public import Solution.TestWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Transport of the derivative weights by the noise average and the monotone implicit step. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

namespace Tests
variable {f g a : ℝ → ℝ} {n m : ℕ} {B C : ℝ}
variable {φ ψ ξ : ι → ℝ → ℝ} {d e : ι → ℝ}


theorem local_weight (n : ℕ) (u : ℝ) (hv : |v| ≤ 1/2) :
    weight n (u+v) ≤ 2*weight n u := by
  have h : (0:ℝ) ∈ Icc (-(1/2):ℝ) (1/2) := by constructor <;> norm_num
  have hc : Continuous (fun z => weight n (u+z)) := (weight_smooth n).continuous.comp
    (continuous_const.add continuous_id)
  obtain ⟨w,hw,hh⟩ := isCompact_Icc.exists_isMaxOn ⟨_,h⟩ hc.continuousOn
  have hm : |w| ≤ 1/2 := abs_le.mpr (by simpa using hw)
  have he : ∀ z, |z| ≤ |w| → |deriv (weight n) (u+z)| ≤ weight n (u+w) := by
    intro z hz
    rw [weight_deriv]
    exact (weight_one ..).trans (hh (by simpa [mem_Icc] using abs_le.mp (hz.trans hm)))
  have ha := scalar_one ((weight_smooth n).differentiable (by simp)) he
  have hp := positive n (u+w)
  exact (show weight n (u+v) ≤ weight n (u+w) from hh (by simpa using abs_le.mp hv)).trans
    (by linarith [(abs_le.mp ha).2,mul_le_mul_of_nonneg_left hm hp.le])

theorem weight_move (n : ℕ) (u : ℝ) (hv : |v| ≤ 1/2) :
    weight n (u+v) ≤ (1+2*|v|)*weight n u := by
  have he : ∀ z, |z| ≤ |v| → |deriv (weight n) (u+z)| ≤ 2*weight n u := fun z hz => by
    rw [weight_deriv]
    exact (weight_one ..).trans (local_weight _ _ (hz.trans hv))
  linarith [(abs_le.mp (scalar_one ((weight_smooth n).differentiable (by simp)) he)).2]

theorem weight_mono (n : ℕ) (hv : |v| ≤ |u|) : weight n v ≤ weight n u := by
  have he := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,sq_abs] at he
  apply pow_le_pow_left₀ (zero_le_one.trans (base_one ..))
  unfold base
  linarith

theorem weight_comp (n : ℕ) (hp : 0 ≤ h) (hh : h ≤ 1/2) (hv : |v| ≤ |u|+h) :
    weight n v ≤ (1+2*h)*weight n u := by
  rcases le_total |v| |u| with he | he
  · exact (weight_mono n he).trans (le_mul_of_one_le_left (positive ..).le (by linarith))
  have ha := weight_move n |u| (show |(|v|-|u|)| ≤ 1/2 from by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [add_sub_cancel,abs_of_nonneg (by linarith : 0 ≤ |v|-|u|)] at ha
  have absw (y : ℝ) : weight n |y| = weight n y := by simp [weight,base]
  rw [absw,absw] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right (by linarith) (positive ..).le)

theorem noise_weight (n : ℕ) (u : ℝ) (hv : |v| ≤ 1/2) :
    noiseStep v (weight n) u ≤ (1+24*tick v)*weight n u := by
  have hp := positive n u
  have he (w : ℝ) (hw : |w| ≤ 1/2) :
      weight n (u+w) - weight n u - w*deriv (weight n) u ≤ 12*weight n u*w^2 := by
    rw [← sq_abs]
    apply (abs_le.mp (scalar_two (weight_smooth n) (by positivity) ?_)).2
    intro z hz
    rw [weight_deriv,weight_deriv₂]
    exact (weight_two ..).trans (by linarith [local_weight n u (hz.trans hw)])
  unfold noiseStep tick
  linarith [he v hv,he (-v) (by simpa using hv)]

end Tests
end KineticCanards.Response
