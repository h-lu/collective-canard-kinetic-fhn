module
public import Solution.DeltaTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Absolute integrability before interchanging the time and probability
integrals. The bound does not require a third moment of the initial law. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace KineticCanards

theorem Test.spatial_bound {V : Plane → ℝ} (hv : Test V) (K b a ε D M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℝ), |m| ≤ M → ∀ p, |spatial K b a ε D m V p| ≤ C := by
  obtain ⟨A,hA,h₁⟩ := (hv.spatial_test K b a ε D 0).sup_bound
  obtain ⟨B,hB,h₂⟩ := (hv.diff (point 1 0)).sup_bound
  refine ⟨A + |K| * |M| * B,by positivity,?_⟩
  intro m hm p
  rw [spatial_split]
  refine (abs_add_le _ _).trans (add_le_add (h₁ _) ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hm.trans (le_abs_self _)) (abs_nonneg _))
    (h₂ p) (abs_nonneg _) (by positivity)

namespace Driven
open Wiener
variable {K b ε D : ℝ} (h : Range K b ε) (a : ℝ) (hD : 0 ≤ D) (m : Signal)
  (q : Law) {V : Plane → ℝ} (hv : Test V) {s t : ℝ}

theorem all_random_meas (D t : ℝ) : Measurable (random h a D m t) := by
  have he : core h a D m t = core h a D m (max t 0) := by
    ext z : 1
    simp only [core,path,max_assoc,max_self]
  have hh : Measurable (core h a D m t) := he.symm ▸ core_meas h a m D (le_max_right t 0)
  exact shift_meas hh ((measurable_value D t).comp measurable_snd)

def moving (h : Range K b ε) (a D : ℝ) (m : Signal) (V : Plane → ℝ)
    (t r : ℝ) (z : Space) := first K b a ε (m r) V (random h a D m r z) (delta D r t z)

include hv

theorem moving_meas (D t : ℝ) : Measurable (Function.uncurry (moving h a D m V t)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · exact fun z => first_cont hv K b a ε m.continuous (state_continuous h a m z.1 (noise D z.2))
      (continuous_const.sub (noise D z.2).continuous)
  intro r
  have hc : Continuous (fun p : Plane × ℝ => first K b a ε (m r) V p.1 p.2) :=
    first_cont hv K b a ε continuous_const continuous_fst continuous_snd
  have hh := hc.measurable.comp ((all_random_meas h a m D r).prodMk (delta_meas D r t))
  simp only [Function.comp_def] at hh
  exact hh

include hD

theorem moving_int (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (Function.uncurry (moving h a D m V t))
      ((volume.restrict (Ioc s t)).prod (product q)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := s) (b := t)).exists_bound_of_continuousOn
    m.continuous.continuousOn
  obtain ⟨C,_,hC⟩ := hv.spatial_bound K b a ε 0 M
  obtain ⟨L,_,hL⟩ := first_error hv K b a ε M
  have hi := ((modulus_pair_int q hD hs ht).const_mul L).add (integrable_const C)
  apply hi.mono' (moving_meas h a m hv D t).aestronglyMeasurable
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := product q)).ae
    (ae_restrict_mem (μ := volume) (s := Ioc s t) measurableSet_Ioc)] with z hz
  have hm := hM z.1 (Ioc_subset_Icc_self hz)
  rw [Real.norm_eq_abs] at hm ⊢
  have he := (abs_sub_abs_le_abs_sub _ _).trans (hL _ hm (random h a D m z.1 z.2) (delta D z.1 t z.2))
  exact (sub_le_iff_le_add.mp he).trans (add_le_add le_rfl (hC _ hm _))

theorem moving_expect {r M L : ℝ}
    (hL : ∀ (n : ℝ), |n| ≤ M → ∀ (p : Plane) (k : ℝ),
      |first K b a ε n V p k - spatial K b a ε 0 n V p| ≤ L * modulus k)
    (hm : |m r| ≤ M) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    |(∫ z, moving h a D m V t r z ∂product q) -
      (∫ z, spatial K b a ε 0 (m r) V (random h a D m r z) ∂product q)| ≤
      L * modulusMean D r t := by
  let F := fun z => spatial K b a ε 0 (m r) V (random h a D m r z)
  have hf : Integrable F (product q) := (hv.spatial_test K b a ε 0 _).comp_int
    (random_meas h a m D hr)
  have hg : Measurable (moving h a D m V t r) :=
    (moving_meas h a m hv D t).comp (measurable_const.prodMk measurable_id)
  have he (z : Space) : ‖moving h a D m V t r z - F z‖ ≤ L * modulus (delta D r t z) := by
    rw [Real.norm_eq_abs]
    exact hL _ hm _ _
  have hi := (modulus_int q hD hr ht).const_mul L
  have hj : Integrable (moving h a D m V t r - F) (product q) :=
    hi.mono' (hg.aestronglyMeasurable.sub hf.1) (ae_of_all _ he)
  have hh : Integrable (moving h a D m V t r) (product q) := by
    simpa only [sub_add_cancel] using hj.add hf
  rw [← integral_sub hh hf,← modulus_expect q hD hr ht,← integral_const_mul,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hi (ae_of_all _ he)

end Driven
end KineticCanards
