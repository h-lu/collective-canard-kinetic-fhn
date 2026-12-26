module

public import Solution.GibbsMoments
public import Solution.ScalarImplicit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The centered scalar Gibbs equation has a unique real tilt for every pair
(σ,x). The lower bound for the tilt derivative on the positive half-line
uses only the positive half of the voltage distribution at h = 0.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Tilt

theorem coeff_h (K : ℝ) (z : Param) (i : Fin 4) :
    fderiv ℝ (coeff K i) z (0,1) = if i = 0 then 1 else 0 := by
  have hd := ((coeff_smooth K i).differentiable (by simp) z).hasFDerivAt
  apply (hd.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).unique
  fin_cases i <;> simp [Function.comp_def, coeff] <;> first
    | exact hasDerivAt_id' _
    | exact hasDerivAt_const _ _

theorem moment_h {K : ℝ} (hK : 128 ≤ K) (n : ℕ) (p : ℝ × ℝ) (h : ℝ) :
    HasDerivAt (fun t => moment K n (p,t)) (moment K (n + 1) (p,h)) h := by
  have hd := (moment_deriv hK n (p,h)).comp_hasDerivAt h
    ((hasDerivAt_const h p).prodMk (hasDerivAt_id' h))
  convert! hd using 1
  simp [gradient, coeff_h]

theorem strict_moment {K : ℝ} (hK : 128 ≤ K) (p : ℝ × ℝ) :
    StrictMono (fun h => moment K 1 (p,h)) := by
  apply strictMono_of_deriv_pos
  intro h
  rw [(moment_h hK 1 p h).deriv]
  exact even_moment_pos hK 1 _

theorem reflect_density (K σ x h u : ℝ) :
    density K ((-σ,x),-h) (-u) = density K ((σ,x),h) u := by
  simp only [density, logDensity_eq]
  congr 1
  ring

theorem reflect_moment (K σ x h : ℝ) (n : ℕ) :
    moment K n ((-σ,x),-h) = (-1) ^ n * moment K n ((σ,x),h) := by
  unfold moment
  rw [← integral_neg_eq_self, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun u => by
    simp only [term, reflect_density]
    rw [neg_eq_neg_one_mul u, mul_pow, mul_assoc]

theorem lower_second {K : ℝ} (hK : 128 ≤ K) (p : ℝ × ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ≥ 0, C ≤ moment K 2 (p,h) := by
  let g (u : ℝ) := (max u 0) ^ 2 * density K (p,0) u
  have hcont : Continuous g := by
    unfold g density logDensity
    fun_prop
  have hpos (u : ℝ) : 0 ≤ g u :=
    mul_nonneg (sq_nonneg _) (density_pos _ _ _).le
  have hle (h : ℝ) (hh : 0 ≤ h) (u : ℝ) : g u ≤ term K 2 (p,h) u := by
    unfold g term
    rcases le_total u 0 with hu | hu
    · rw [max_eq_right hu, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact mul_nonneg (sq_nonneg _) (density_pos _ _ _).le
    · rw [max_eq_left hu]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (sq_nonneg _)
      rcases p with ⟨σ,x⟩
      simp only [logDensity_eq]
      linarith [mul_nonneg hh hu]
  have hi : Integrable g := (integrable_term hK 2 (p,0)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos u)]
      exact hle 0 le_rfl u)
  refine ⟨∫ u, g u, integral_pos_of_integrable_nonneg_ne_zero hcont hi hpos (x := 1) ?_,
    fun h hh => integral_mono hi (integrable_term hK _ _) (hle h hh)⟩
  simpa [g] using (density_pos K (p,0) 1).ne'

theorem positive_moment {K : ℝ} (hK : 128 ≤ K) (p : ℝ × ℝ) :
    ∃ h : ℝ, 0 < h ∧ 0 < moment K 1 (p,h) := by
  obtain ⟨C, hc, hl⟩ := lower_second hK p
  let H := (|moment K 1 (p,0)| + 1) / C
  have hh : 0 < H := by unfold H; positivity
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope
    (fun h => moment K 1 (p,h)) (fun h => moment K 2 (p,h)) hh
    (fun h _ => (moment_h hK 1 p h).continuousAt.continuousWithinAt)
    (fun h _ => moment_h hK 1 p h)
  rw [sub_zero, eq_div_iff hh.ne'] at he
  have hh' : C * H = |moment K 1 (p,0)| + 1 := mul_div_cancel₀ _ hc.ne'
  refine ⟨H, hh, ?_⟩
  have hn := neg_le_abs (moment K 1 (p,0))
  linarith [mul_le_mul_of_nonneg_right (hl t ht.1.le) hh.le]

theorem center_exists {K : ℝ} (hK : 128 ≤ K) (p : ℝ × ℝ) :
    ∃ h : ℝ, moment K 1 (p,h) = 0 := by
  rcases p with ⟨σ, x⟩
  obtain ⟨h, hh, hp⟩ := positive_moment hK (σ,x)
  obtain ⟨l, hl, hn⟩ := positive_moment hK (-σ,x)
  have hm := reflect_moment K (-σ) x l 1
  rw [neg_neg, pow_one] at hm
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (a := -l) (b := h)
    (f := fun t => moment K 1 ((σ,x),t)) (by linarith)
    (fun t _ => (moment_h hK 1 _ t).continuousAt.continuousWithinAt)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, hp.le⟩)
  exact ⟨t, ht⟩

/-- The unique tilt, defined by choice without any differentiability assumptions. -/
def center (K : ℝ) (p : ℝ × ℝ) :=
  if hK : 128 ≤ K then (center_exists hK p).choose else 0

theorem center_eq {K : ℝ} (hK : 128 ≤ K) (p : ℝ × ℝ) :
    moment K 1 (p, center K p) = 0 := by
  rw [center, dite_eq_left hK]
  exact (center_exists hK p).choose_spec

theorem center_iff {K : ℝ} (hK : 128 ≤ K) (p : ℝ × ℝ) (h : ℝ) :
    moment K 1 (p,h) = 0 ↔ h = center K p :=
  ⟨fun e => (strict_moment hK p).injective (e.trans (center_eq hK p).symm),
    fun e => e.symm ▸ center_eq hK p⟩

theorem center_smooth {K : ℝ} (hK : 128 ≤ K) : ContDiff ℝ ∞ (center K) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact ScalarImplicit.root_smooth (F := moment K 1)
    (moment_smooth hK 1).contDiffAt (moment_h hK 1 _ _) (even_moment_pos hK 1 _).ne'
    univ_mem (Eventually.of_forall fun z t _ => center_iff hK z t)

theorem center_neg {K : ℝ} (hK : 128 ≤ K) (σ x : ℝ) :
    center K (-σ,x) = -center K (σ,x) := by
  symm
  rw [← center_iff hK, reflect_moment, center_eq hK, mul_zero]

theorem center_zero {K : ℝ} (hK : 128 ≤ K) (x : ℝ) : center K (0,x) = 0 := by
  have h := center_neg hK 0 x
  rw [neg_zero] at h
  linarith

end KineticCanards.Tilt
