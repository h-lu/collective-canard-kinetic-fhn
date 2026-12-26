module
public import Solution.Shift
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Estimates in the root mean square norm on a common probability space. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace KineticCanards

variable {Ω Ω' E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [NormedAddCommGroup F] {P : Measure Ω} {P' : Measure Ω'}
    {X Y : Ω → E}

def rms (P : Measure Ω) (X : Ω → E) := (eLpNorm X 2 P).toReal

theorem rms_nonneg (P : Measure Ω) (X : Ω → E) : 0 ≤ rms P X := ENNReal.toReal_nonneg

theorem rms_mono_real (hx : MemLp X 2 P) {Y : Ω → ℝ} (hy : MemLp Y 2 P)
    (h : ∀ ω, ‖X ω‖ ≤ Y ω) : rms P X ≤ rms P Y :=
  ENNReal.toReal_mono hy.ne (eLpNorm_mono_real hx.aestronglyMeasurable h)

theorem rms_add (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    rms P (X + Y) ≤ rms P X + rms P Y := by
  unfold rms
  rw [← ENNReal.toReal_add hx.ne hy.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx.ne,hy.ne⟩)
    (eLpNorm_add_le (by norm_num))

theorem rms_norm (hx : MemLp X 2 P) : rms P (fun ω => ‖X ω‖) = rms P X := by
  rw [rms,rms,eLpNorm_norm X hx.aestronglyMeasurable]

theorem rms_smul [NormedSpace ℝ E] (P : Measure Ω) (c : ℝ) (X : Ω → E) :
    rms P (c • X) = |c| * rms P X := by
  rw [rms,rms,eLpNorm_const_smul,ENNReal.toReal_mul,← ofReal_norm,
    ENNReal.toReal_ofReal (norm_nonneg _),Real.norm_eq_abs]

theorem rms_comp {u : Ω' → Ω} (hx : MemLp X 2 P) (hu : MeasurePreserving u P' P) :
    rms P' (X ∘ u) = rms P X := by
  rw [rms,rms,eLpNorm_comp_measurePreserving hx.aestronglyMeasurable hu]

variable [IsProbabilityMeasure P]

theorem rms_const (P : Measure Ω) [IsProbabilityMeasure P] (c : E) :
    rms P (fun _ => c) = ‖c‖ := by
  rw [rms, eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero P),
    measure_univ, ENNReal.one_rpow,mul_one,← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]

theorem integral_norm_le_rms (hx : MemLp X 2 P) : ∫ ω, ‖X ω‖ ∂P ≤ rms P X := by
  have h : (∫ ω, ‖X ω‖ ∂P) = (∫⁻ ω, ‖X ω‖ₑ ∂P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun ω => norm_nonneg (X ω))
      hx.aestronglyMeasurable.norm]
    simp only [ofReal_norm]
  rw [h,← eLpNorm_one_eq_lintegral_eNorm hx.aestronglyMeasurable]
  exact ENNReal.toReal_mono hx.ne (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

theorem norm_integral_le_rms [NormedSpace ℝ E] (hx : MemLp X 2 P) :
    ‖∫ ω, X ω ∂P‖ ≤ rms P X := (norm_integral_le_integral_norm _).trans (integral_norm_le_rms hx)

theorem rms_affine {Y : Ω → ℝ} {a b : ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ ω, ‖X ω‖ ≤ a + b * |Y ω|) :
    rms P X ≤ a + b * rms P Y := by
  have h₁ : MemLp (fun _ => a) 2 P := memLp_const _
  have h₂ : MemLp (b • (fun ω => ‖Y ω‖)) 2 P := hy.norm.const_mul b
  apply le_trans (rms_mono_real hx (h₁.add h₂) h)
  apply (rms_add h₁ h₂).trans
  rw [rms_const,Real.norm_eq_abs,abs_of_nonneg ha,rms_smul,abs_of_nonneg hb,rms_norm hy]

theorem w₂_map_rms_le {F G : Ω → Plane} (hF : MemLp F 2 P) (hG : MemLp G 2 P)
    {μ ν : Law} (hμ : μ.val = P.map F) (hν : ν.val = P.map G) :
    W₂ μ ν ≤ rms P (F - G) := by
  rw [show μ = lawOf hF from Subtype.ext hμ, show ν = lawOf hG from Subtype.ext hν]
  exact w₂_lawOf_le hF hG

end KineticCanards
