module
public import Solution.GibbsTransport
import Mathlib.Tactic.Linarith

/-! The scalar response is the monotone inverse of the calibrated forcing.
The estimates below hold on the full line, including the tails of a random fibre. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Gibbs

def average (K D : ℝ) (ζ : Measure ℝ) (m : ℝ) := ∫ w, response K D m w ∂ζ

variable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D)
include hK hd

theorem response_as_integral (m w : ℝ) :
    response K D m w = ∫ u, quantile K D m w u ∂unit :=
  (quantile_integral hK hd m w id measurable_id).symm

theorem response_mono {m n w r : ℝ} (h : K*m - w ≤ K*n - r) :
    response K D m w ≤ response K D n r := by
  rw [response_as_integral hK hd,response_as_integral hK hd]
  exact integral_mono ((quantile_memLp hK hd _ _).integrable Fact.out)
    ((quantile_memLp hK hd _ _).integrable Fact.out) (quantile_mono hK hd h)

theorem response_shift (m w n : ℝ) :
    response K D m w = response K D n (w + K*(n-m)) := by
  apply le_antisymm <;> apply response_mono hK hd <;> linarith

theorem forcing (m w : ℝ) :
    K * (response K D m w - m) = Tilt.graph K D (response K D m w) - w := by
  have h := (response_graph hK hd (response K D m w) (w + K*(response K D m w - m))).mp
    (response_shift hK hd m w (response K D m w)).symm
  linarith

theorem response_bound (m w n r : ℝ) :
    |response K D m w - response K D n r| ≤ 2 * |m - n| + |w - r| := by
  rw [response_as_integral hK hd,response_as_integral hK hd,← integral_sub
    ((quantile_memLp hK hd _ _).integrable Fact.out)
    ((quantile_memLp hK hd _ _).integrable Fact.out),← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (f := fun u => quantile K D m w u - quantile K D n r u) (μ := unit)
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact displacement hK hd m w n r u)

variable {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ)
include hζ

theorem average_bound (m n : ℝ) :
    |average K D ζ m - average K D ζ n| ≤ 2 * |m-n| := by
  have h := (x_bound (joint hK hd m hζ) (joint hK hd n hζ)).trans (joint_le hK hd hζ m n)
  rwa [joint_mean,joint_mean] at h

theorem average_continuous : Continuous (average K D ζ) := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro m n
  simpa only [Real.dist_eq,NNReal.coe_ofNat] using average_bound hK hd hζ m n

theorem average_mono : Monotone (average K D ζ) := by
  intro m n h
  exact integral_mono (response_integrable hK hd m hζ) (response_integrable hK hd n hζ)
    (fun w => response_mono hK hd (sub_le_sub (mul_le_mul_of_nonneg_left h (by linarith)) le_rfl))

theorem average_graph_dist (m : ℝ) :
    |average K D ζ m - m| ≤ spread ζ (Tilt.graph K D m) := by
  let r := Tilt.graph K D m
  have hi : MemLp (fun w => w-r) 2 ζ := hζ.sub (memLp_const r)
  have h := integral_norm_le_rms hi
  have he := (response_graph hK hd m r).mpr rfl
  have h₀ : (∫ w, response K D m w - m ∂ζ) = average K D ζ m - m := by
    rw [integral_sub (response_integrable hK hd m hζ) (integrable_const _)]
    simp [average]
  rw [← h₀,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((response_integrable hK hd m hζ).sub (integrable_const _)).norm
    (hi.integrable Fact.out).norm ?_).trans h)
  intro w
  have hb := response_bound hK hd m w m r
  simpa [he] using hb

end KineticCanards.Gibbs
