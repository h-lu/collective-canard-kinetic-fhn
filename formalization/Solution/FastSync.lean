module
public import Solution.Damping
import Mathlib.Tactic.Linarith

/-!
From pathwise comparison to a probability estimate. The coupling obligation
below is kept explicit until supplied by the solution of the driven problem.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open Real (exp)
open scoped Topology
namespace KineticCanards

section Common
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Law} {X : Ω → Plane}

theorem sample_x (h : MeasurePreserving X P μ.val) : x μ = ∫ ω, X ω 0 ∂P := by
  rw [x,← h.map_eq,integral_map h.aemeasurable
    (coordinate_lipschitz 0).continuous.measurable.aestronglyMeasurable]

theorem sample_integrable (h : MeasurePreserving X P μ.val) :
    Integrable (fun ω => X ω 0) P := by
  have hi := coordinate_integrable μ 0
  rw [← h.map_eq] at hi
  exact hi.comp_measurable h.measurable

theorem rms_affine_ae [IsProbabilityMeasure P] {Y : Ω → ℝ} {a b : ℝ}
    (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ ω ∂P, ‖X ω‖ ≤ a + b * |Y ω|) : rms P X ≤ a + b * rms P Y := by
  have h₁ : MemLp (fun _ => a) 2 P := memLp_const _
  have h₂ : MemLp (b • (fun ω => ‖Y ω‖)) 2 P := hy.norm.const_mul b
  apply le_trans (b := rms P ((fun _ => a) + b • (fun ω => ‖Y ω‖)))
  · exact ENNReal.toReal_mono (h₁.add h₂).ne
      (eLpNorm_mono_ae_real hx.aestronglyMeasurable h)
  apply (rms_add h₁ h₂).trans
  rw [rms_const,Real.norm_eq_abs,abs_of_nonneg ha,rms_smul,abs_of_nonneg hb,rms_norm hy]

end Common
namespace Fast
open Gibbs

/-- Synchronous realization up to time t with any initial coupling.
The second coordinate process uses a fixed input n. Its initial
distribution is the stationary distribution for this *linear* drift. -/
def Sync {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (b a : ℝ) : Prop :=
  ∀ {ν : ℝ → Law}, FP K b a 0 D (Ici 0) ν →
  ∀ {u t : ℝ}, 0 ≤ u → u ≤ t →
  ∀ {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ) (n : ℝ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → Plane}, MeasurePreserving X P (ν u).val →
    MeasurePreserving Y P (joint hK hd n hζ).val →
    ∃ π : Measure (Ω × Plane × Plane), IsProbabilityMeasure π ∧
      MeasurePreserving Prod.fst π P ∧
      MeasurePreserving (fun z => z.2.1) π (ν t).val ∧
      MeasurePreserving (fun z => z.2.2) π (joint hK hd n hζ).val ∧
      ∀ᵐ z ∂π, Gap K (x ∘ ν) n u t (X z.1) (Y z.1) z.2.1 z.2.2

variable {K D b a u t : ℝ} {hK : 128 ≤ K} {hd : 0 < D} (H : Sync hK hd b a)
    {ν : ℝ → Law} (hν : FP K b a 0 D (Ici 0) ν)
    (hu : 0 ≤ u) (ht : u ≤ t)
    {ζ : Measure ℝ} [IsProbabilityMeasure ζ] {hζ : MemLp id 2 ζ} {n : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → Plane} (hX : MeasurePreserving X P (ν u).val)
    (hY : MeasurePreserving Y P (joint hK hd n hζ).val)
    {M : Ω → ℝ} (hM : MemLp M 2 P) (hM₀ : ∀ ω, 0 ≤ M ω) {c : ℝ} (hc : 0 ≤ c)
    (hw : ∀ ω, |X ω 1 - Y ω 1| ≤ c*M ω)

include H hν hu ht hX hY hM hM₀ hc hw

theorem Sync.one_sided {σ : ℝ} (hσ : |σ| = 1)
    (hv : ∀ ω, σ * (X ω 0 - Y ω 0) ≤ M ω)
    (hm : ∀ v ∈ Icc u t, σ * (x (ν v) - n) ≤ 0) :
    σ * (x (ν t) - average K D ζ n) ≤ (c + exp (u-t)) * rms P M := by
  obtain ⟨π,hπ,hp,hf,hg,hgaps⟩ := H hν hu ht hζ n hX hY
  let _ := hπ
  have hi := hM.comp_measurePreserving hp
  have h₁ := sample_integrable hf
  have h₂ := sample_integrable hg
  have hl : 0 ≤ c + exp (u-t) := by positivity
  rw [Gibbs.average,← joint_mean hK hd _ hζ, sample_x hf, sample_x hg,
    ← integral_sub h₁ h₂,← integral_const_mul]
  apply le_trans (b := ∫ z, (c+exp (u-t)) * (M ∘ Prod.fst) z ∂π)
  · apply integral_mono_ae ((h₁.sub h₂).const_mul _) ((hi.integrable Fact.out).const_mul _)
    filter_upwards [hgaps] with z hz
    have h := hz.bound hK ht hσ le_rfl (hM₀ z.1) (hv z.1) hm
    change σ * (z.2.1 0 - z.2.2 0) ≤ (c+exp (u-t)) * M z.1
    linarith [hw z.1]
  rw [integral_const_mul,← rms_comp hM hp]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (norm_integral_le_rms hi)) hl

omit hM₀ in
theorem Sync.two_sided {A : ℝ} (hA : 0 ≤ A)
    (hv : ∀ ω, |X ω 0 - Y ω 0| ≤ M ω)
    (hm : ∀ v ∈ Icc u t, |x (ν v) - n| ≤ A) :
    W₂ (ν t) (joint hK hd n hζ) ≤ 2*A + (2*c + exp (u-t)) * rms P M := by
  obtain ⟨π,hπ,hp,hf,hg,hgaps⟩ := H hν hu ht hζ n hX hY
  let _ := hπ
  have hi := hM.comp_measurePreserving hp
  have h₁ : MemLp (fun z => z.2.1) 2 π := (ν t).property.2.comp_measurePreserving hf
  have h₂ : MemLp (fun z => z.2.2) 2 π := (joint hK hd n hζ).property.2.comp_measurePreserving hg
  apply (w₂_map_rms_le h₁ h₂ hf.map_eq.symm hg.map_eq.symm).trans
  rw [← rms_comp hM hp]
  apply rms_affine_ae (h₁.sub h₂) hi (by positivity) (by positivity)
  filter_upwards [hgaps] with z hz
  have h := hz.dist hK ht hA (hv z.1) hm
  simp only [Function.comp_apply,Pi.sub_apply,abs_of_nonneg ((abs_nonneg _).trans (hv z.1))]
  linarith [hw z.1]

end Fast
end KineticCanards
