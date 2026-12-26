module

public import Statement
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Centered voltage Gibbs weights. All real σ, including zero and negative
values, are used here. The Gaussian majorant is uniform in σ and x.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Real
open scoped Topology ContDiff

namespace KineticCanards.Tilt

/-- Parameters ((σ,x),h) in the centered variable u of §2.3. -/
abbrev Param := (ℝ × ℝ) × ℝ

def coeff (K : ℝ) : Fin 4 → Param → ℝ
  | 0 => fun z => z.2
  | 1 => fun z => -(K - 1 + z.1.2 ^ 2) / 2
  | 2 => fun z => -(z.1.1 * z.1.2) / 3
  | 3 => fun z => -z.1.1 ^ 2 / 12

def logDensity (K : ℝ) (z : Param) (u : ℝ) : ℝ :=
  ∑ i : Fin 4, u ^ (i.val + 1) * coeff K i z

def density (K : ℝ) (z : Param) (u : ℝ) := exp (logDensity K z u)

def term (K : ℝ) (n : ℕ) (z : Param) (u : ℝ) := u ^ n * density K z u

def moment (K : ℝ) (n : ℕ) (z : Param) := ∫ u, term K n z u

theorem coeff_smooth (K : ℝ) (i : Fin 4) : ContDiff ℝ ∞ (coeff K i) := by
  fin_cases i <;> simp [coeff] <;> fun_prop

theorem logDensity_eq (K σ x h u : ℝ) :
    logDensity K ((σ,x),h) u =
      h * u - (K - 1 + x ^ 2) * u ^ 2 / 2 - σ * x * u ^ 3 / 3 - σ ^ 2 * u ^ 4 / 12 := by
  simp [logDensity, Fin.sum_univ_succ, coeff]
  ring

theorem continuous_term (K : ℝ) (n : ℕ) (z : Param) : Continuous (term K n z) := by
  unfold term density logDensity
  fun_prop

theorem density_pos (K : ℝ) (z : Param) (u : ℝ) : 0 < density K z u := exp_pos _

theorem logDensity_le {K : ℝ} (hK : 128 ≤ K) (z : Param) (u : ℝ) :
    logDensity K z u ≤ z.2 ^ 2 - u ^ 2 := by
  rcases z with ⟨⟨σ, x⟩, h⟩
  rw [logDensity_eq]
  dsimp
  have hku := mul_nonneg (sub_nonneg.mpr hK) (sq_nonneg u)
  linarith [sq_nonneg (σ * u ^ 2 + 2 * x * u), sq_nonneg (x * u),
    sq_nonneg (h - u), sq_nonneg h, sq_nonneg u]

def majorant (n : ℕ) (C : ℝ) (u : ℝ) := ‖u ^ n * exp (-(1 : ℝ) * u ^ 2)‖ * exp C

theorem integrable_majorant (n : ℕ) (C : ℝ) : Integrable (majorant n C) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simp only [Real.rpow_natCast] at hi
  exact hi.norm.mul_const _

theorem term_le {K C : ℝ} (hK : 128 ≤ K) (n : ℕ) {z : Param} (hz : z.2 ^ 2 ≤ C) (u : ℝ) :
    ‖term K n z u‖ ≤ majorant n C u := by
  unfold term density majorant
  rw [norm_mul, norm_mul, mul_assoc, Real.norm_eq_abs (exp _), Real.norm_eq_abs (exp _),
    abs_of_pos (exp_pos _), abs_of_pos (exp_pos _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact Real.exp_le_exp.mpr (by linarith [logDensity_le hK z u])

theorem integrable_term {K : ℝ} (hK : 128 ≤ K) (n : ℕ) (z : Param) :
    Integrable (term K n z) :=
  (integrable_majorant n (z.2 ^ 2)).mono' (continuous_term K n z).aestronglyMeasurable
    (ae_of_all _ (term_le hK n le_rfl))

theorem integrable_density {K : ℝ} (hK : 128 ≤ K) (z : Param) :
    Integrable (density K z) := by
  have h : term K 0 z = density K z := by ext u; simp [term]
  rw [← h]
  exact integrable_term hK 0 z

theorem even_moment_pos {K : ℝ} (hK : 128 ≤ K) (n : ℕ) (z : Param) :
    0 < moment K (2 * n) z := by
  apply integral_pos_of_integrable_nonneg_ne_zero (continuous_term K _ z)
    (integrable_term hK _ z) (x := 1)
  · intro u
    exact mul_nonneg (by rw [mul_comm, pow_mul]; exact sq_nonneg _) (density_pos K z u).le
  · simpa [term] using (density_pos K z 1).ne'

theorem mass_pos {K : ℝ} (hK : 128 ≤ K) (z : Param) : 0 < (∫ u, density K z u) := by
  simpa [moment, term] using even_moment_pos hK 0 z

end KineticCanards.Tilt
