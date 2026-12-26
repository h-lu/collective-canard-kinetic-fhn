module
public import Solution.NoiseMoments
public import Solution.MeanSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Realization on the product of the supplied initial law and Wiener space. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ENNReal
namespace KineticCanards

theorem rms_integral {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {X : Ω → E} (hx : AEStronglyMeasurable X P) :
    rms P X = √(∫ ω, ‖X ω‖^2 ∂P) := by
  rw [rms,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hx,
    ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun _ => sq_nonneg _)) (hx.norm.pow 2)]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_two,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

namespace Driven
open Wiener
abbrev Space := Plane × Ω
def product (q : Law) := q.val.prod P

instance product_prob (q : Law) : IsProbabilityMeasure (product q) := by
  let _ := q.property.1
  unfold product
  infer_instance

def core {K b ε : ℝ} (h : Range K b ε) (a D : ℝ) (m : Signal) (t : ℝ) (z : Space) :=
  path h a m z.1 (noise D z.2) t

def random {K b ε : ℝ} (h : Range K b ε) (a D : ℝ) (m : Signal) (t : ℝ) (z : Space) :=
  state h a m z.1 (noise D z.2) t

def kick (D t : ℝ) (z : Space) := point (noise D z.2 t) 0

variable {K b ε D : ℝ} (h : Range K b ε) (a : ℝ) (hD : 0 ≤ D)
    (m : Signal) (q : Law) {s t T : ℝ}

theorem random_eq (D t : ℝ) :
    random h a D m t = core h a D m t + kick D t := by
  ext z : 1
  exact shift_add _ _

theorem with_noise {F : Plane × Signal → Plane} (hf : Continuous F) (D : ℝ) :
    Measurable (fun z : Space => F (z.1,noise D z.2)) := by
  have hpair : Measurable (fun z : Space => (z.1,noise D z.2)) :=
    measurable_fst.prodMk ((measurable_noise D).comp measurable_snd)
  exact hf.measurable.comp hpair

theorem core_meas (D : ℝ) (ht : 0 ≤ t) : Measurable (core h a D m t) :=
  with_noise (path_input_continuous h a m ht) D

theorem random_meas (D : ℝ) (ht : 0 ≤ t) : Measurable (random h a D m t) :=
  with_noise (state_input_continuous h a m ht) D

include hD in
theorem envelope_int (K b ε T : ℝ) :
    Integrable (fun z : Space => envelope K b a ε m (noise D z.2) T z.1) (product q) := by
  let _ := q.property.1
  have hq := (memLp_two_iff_integrable_sq_norm q.property.2.aestronglyMeasurable).mp
    q.property.2
  have hm := envelope_integrable K b a ε m hD T
  exact ((hq.comp_fst P).add (hm.comp_snd q.val)).const_mul _

include hD in
theorem core_mem (ht : 0 ≤ t) : MemLp (core h a D m t) 2 (product q) := by
  have hm := (core_meas h a m D ht).aestronglyMeasurable (μ := product q)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (envelope_int a hD m q K b ε t).mono' (hm.norm.pow 2)
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact envelope_bound h a m z.1 (noise D z.2) ⟨ht,le_rfl⟩

include hD in
theorem kick_mem (ht : 0 ≤ t) : MemLp (kick D t) 2 (product q) := by
  let _ := q.property.1
  exact point_memLp ((noise_memLp hD ht).comp_snd q.val) (memLp_const _)

include hD in
theorem random_mem (ht : 0 ≤ t) : MemLp (random h a D m t) 2 (product q) := by
  rw [random_eq]
  exact (core_mem h a hD m q ht).add (kick_mem hD q ht)

/-- For negative arguments use the starting law. -/
def evolution (h : Range K b ε) (a : ℝ) (hD : 0 ≤ D) (m : Signal) (q : Law) (t : ℝ) : Law :=
  lawOf (random_mem h a hD m q (le_max_right t 0))

theorem evolution_map (ht : 0 ≤ t) :
    MeasurePreserving (random h a D m t) (product q) (evolution h a hD m q t).val := by
  refine ⟨random_meas h a m D ht,?_⟩
  change _ = (product q).map (random h a D m (max t 0))
  rw [max_eq_left ht]

@[simp] theorem random_zero (D : ℝ) (z : Space) : random h a D m 0 z = z.1 :=
  state_zero h a m z.1 (noise_zero _ _)

@[simp] theorem evolution_zero : evolution h a hD m q 0 = q := by
  apply Subtype.ext
  rw [← (evolution_map h a hD m q le_rfl).map_eq,show random h a D m 0 = Prod.fst from
    funext (random_zero _ _ _ _)]
  exact Measure.fst_prod

end Driven
end KineticCanards
