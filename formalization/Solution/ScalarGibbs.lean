module
public import Solution.GibbsGraph
public import Solution.Observables
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
Normalization of (1.4) and the exact consequence of the rectangle identity
when the recovery law is a point mass.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace KineticCanards
namespace Gibbs

def Z (K D m w : ℝ) := ∫ v, weight K D m w v

def ρ (K D m w v : ℝ) := weight K D m w v / Z K D m w

def voltage (K D m w : ℝ) : Measure ℝ :=
  volume.withDensity (fun v => ENNReal.ofReal (ρ K D m w v))

def response (K D m w : ℝ) := ∫ v, v ∂(voltage K D m w)

theorem weight_joint (K D m : ℝ) :
    Continuous (fun p : ℝ × ℝ => weight K D m p.1 p.2) := by
  unfold weight
  fun_prop

theorem weight_integral_measurable (K D m : ℝ) (A : Set ℝ) :
    Measurable (fun w => ∫ v in A, weight K D m w v) :=
  ((weight_joint K D m).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict A)).measurable

theorem Z_measurable (K D m : ℝ) : Measurable (Z K D m) :=
  ((weight_joint K D m).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ))).measurable

theorem ρ_measurable (K D m : ℝ) :
    Measurable (fun p : ℝ × ℝ => ρ K D m p.1 p.2) :=
  (weight_joint K D m).measurable.div ((Z_measurable K D m).comp measurable_fst)

theorem ρ_continuous (K D m w : ℝ) : Continuous (ρ K D m w) :=
  (weight_cont K D m w).div_const _

variable {K D : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (m w : ℝ)
include hK hd

theorem Z_pos : 0 < Z K D m w := weight_integral_pos hK hd m w

theorem ρ_pos (v : ℝ) : 0 < ρ K D m w v :=
  div_pos (weight_pos _ _ _ _ _) (Z_pos hK hd m w)

theorem ρ_integrable : Integrable (ρ K D m w) :=
  (weight_integrable hK hd m w).div_const _

theorem integral_ρ : ∫ v, ρ K D m w v = 1 := by
  unfold ρ
  rw [integral_div]
  exact div_self (Z_pos hK hd m w).ne'

theorem voltage_apply {A : Set ℝ} (ha : MeasurableSet A) :
    voltage K D m w A = ENNReal.ofReal ((∫ v in A, weight K D m w v) / Z K D m w) := by
  rw [voltage, withDensity_apply _ ha, ← ofReal_integral_eq_lintegral_ofReal
    (ρ_integrable hK hd m w).integrableOn (ae_of_all _ fun v => (ρ_pos hK hd m w v).le)]
  unfold ρ
  rw [integral_div]

theorem voltage_prob : IsProbabilityMeasure (voltage K D m w) := by
  constructor
  rw [voltage_apply hK hd _ _ MeasurableSet.univ, Measure.restrict_univ]
  change ENNReal.ofReal (Z K D m w / Z K D m w) = 1
  rw [div_self (Z_pos hK hd m w).ne',ENNReal.ofReal_one]

theorem voltage_integral (g : ℝ → ℝ) :
    (∫ v, g v ∂(voltage K D m w)) = (∫ v, g v * weight K D m w v) / Z K D m w := by
  rw [voltage, integral_withDensity_eq_integral_toReal_smul
    (ρ_continuous K D m w).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  simp only [ENNReal.toReal_ofReal (ρ_pos hK hd m w v).le,smul_eq_mul]
  unfold ρ
  ring

theorem response_iff :
    response K D m w = m ↔ meanConsistent K D m w := by
  have hi : Integrable (fun v => v * weight K D m w v) := by
    simpa using weight_moment hK hd m w 1
  rw [response,voltage_integral hK hd,div_eq_iff (Z_pos hK hd m w).ne']
  exact ⟨fun he => ⟨weight_integrable hK hd m w,hi,Z_pos hK hd m w,he⟩,fun h => h.2.2.2⟩

theorem response_graph : response K D m w = m ↔ w = Tilt.graph K D m :=
  (response_iff hK hd m w).trans (Tilt.consistency hK hd m w).symm

end Gibbs

theorem conditionalGibbs.voltage_dirac {K D : ℝ} {q : Law} {w : ℝ}
    (h : conditionalGibbs K D q) (hK : 128 ≤ K) (hd : 0 < D)
    (hw : recovery q = Measure.dirac w) :
    q.val.map (fun p => p 0) = Gibbs.voltage K D (x q) w := by
  ext A ha
  have he := (h.2 A univ ha MeasurableSet.univ).2
  rw [hw, Measure.restrict_univ,lintegral_dirac] at he
  rw [Measure.map_apply (coordinate_lipschitz 0).continuous.measurable ha,
    Gibbs.voltage_apply hK hd _ _ ha]
  simpa only [mem_univ, and_true, Gibbs.Z] using! he

theorem conditionalGibbs.graph_dirac {K D : ℝ} {q : Law} {w : ℝ}
    (h : conditionalGibbs K D q) (hK : 128 ≤ K) (hd : 0 < D)
    (hw : recovery q = Measure.dirac w) : w = Tilt.graph K D (x q) := by
  apply (Gibbs.response_graph hK hd _ _).mp
  rw [Gibbs.response, ← h.voltage_dirac hK hd hw]
  exact integral_map (coordinate_lipschitz 0).continuous.measurable.aemeasurable
      measurable_id.aestronglyMeasurable

end KineticCanards
