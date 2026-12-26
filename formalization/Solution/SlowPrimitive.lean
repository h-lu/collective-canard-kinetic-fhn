module
public import Solution.SlowGeometry
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
A time primitive on recovery space. The voltage coordinate is only used to
label a closed subinterval of the rise. The proof works on both orientations
of the equilibrium graph and does not differentiate an inverse phase map.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards

theorem eventually_witness {α β : Type*} [Nonempty β] {l : Filter α} {p : α → β → Prop}
    (h : ∀ᶠ x in l, ∃ y, p x y) : ∃ f : α → β, ∀ᶠ x in l, p x (f x) := by
  classical
  refine ⟨fun x => Classical.epsilon (p x), h.mono fun x hx => Classical.epsilon_spec hx⟩

theorem tendsto_on_compact {α E H : Type*} [TopologicalSpace E] [TopologicalSpace H]
    {s : Set H} {l : Filter α} {u : α → E} {v : α → H} {p : E} {c : ℝ} {F : E × H → ℝ}
    (hs : IsCompact s) (hF : Continuous F) (h : ∀ z ∈ s, F (p,z) = c)
    (hu : Tendsto u l (𝓝 p)) (hv : ∀ᶠ a in l, v a ∈ s) :
    Tendsto (fun a => F (u a,v a)) l (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hn := uniform_lt (p := p) hs (hF.dist (continuous_const (y := c)))
    (continuous_const (y := ε)) (by intro z hz; simpa [h z hz])
  filter_upwards [hu.eventually hn,hv] with a ha hb
  exact ha _ hb

/-- Extend the reciprocal drift in recovery coordinates off the reference arc. -/
theorem reference_extension {u v : ℝ} {W Q : ℝ → ℝ}
    (hw : Continuous W) (hinj : InjOn W (Icc u v)) (hq : Continuous Q)
    (hn : ∀ z ∈ Icc u v, Q z ≠ 0) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ z ∈ Icc u v, g (W z) = (Q z)⁻¹ := by
  have he := (hw.continuousOn (s := Icc u v)).domRestrict.isClosedEmbedding
    (fun x y h => Subtype.ext (hinj x.property y.property h))
  have hc : ContinuousOn (fun z => (Q z)⁻¹) (Icc u v) := hq.continuousOn.inv₀ hn
  obtain ⟨g,hg⟩ := ContinuousMap.exists_extension' he ⟨_,hc.domRestrict⟩
  exact ⟨g,g.continuous,fun z hz => congrFun hg ⟨z,hz⟩⟩

theorem time_primitive {u v : ℝ} {W dW Q : ℝ → ℝ}
    (hu : u < v) (hw : ∀ z, HasDerivAt W (dW z) z) (hinj : InjOn W (Icc u v))
    (hq : Continuous Q) (hn : ∀ z ∈ Icc u v, Q z ≠ 0)
    (hi : IntegrableOn (fun z => dW z / Q z) (Icc u v)) :
    ∃ F g : ℝ → ℝ, Continuous g ∧ (∀ y, HasDerivAt F (g y) y) ∧
      (∀ z ∈ Icc u v, g (W z) * Q z = 1) ∧
      F (W v) - F (W u) = ∫ z in Icc u v, dW z / Q z := by
  have hc := continuous_iff_continuousAt.mpr (fun z => (hw z).continuousAt)
  obtain ⟨g,hg,he⟩ := reference_extension hc hinj hq hn
  let F := fun y => ∫ w in (0:ℝ)..y, g w
  have hd : ∀ y, HasDerivAt F (g y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  refine ⟨F,g,hg,hd,fun z hz => by rw [he z hz, inv_mul_cancel₀ (hn z hz)], ?_⟩
  have hcomp : ∀ z ∈ uIcc u v, HasDerivAt (F ∘ W) (dW z / Q z) z := by
    rw [uIcc_of_le hu.le]
    intro z hz
    simpa only [he z hz, div_eq_mul_inv, mul_comm] using (hd (W z)).comp z (hw z)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.le]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.le).mpr hi)).symm

end KineticCanards
