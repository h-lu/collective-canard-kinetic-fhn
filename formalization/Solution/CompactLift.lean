module
public import Solution.WellPosed
public import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Transfer a pathwise property of endpoints without assuming that
an arbitrary existential predicate on paths is Borel measurable. The
source random variables take values in a Polish space. Their images
on compact sets give Borel witnesses of arbitrarily high probability. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards

theorem ae_of_compact_lift {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [T2Space F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {P : Measure α} [IsProbabilityMeasure P] {f : α → β} {S : α → E} {T : E → F} {R : β → F}
    {A : Set E} {Q : F → Prop} (hf : Measurable f) (hS : Measurable S)
    (hT : Continuous T) (hR : Measurable R) (he : ∀ x, R (f x) = T (S x))
    (hA : MeasurableSet A) (ha : ∀ x, S x ∈ A) (hq : ∀ z ∈ A, Q (T z)) :
    ∀ᵐ y ∂P.map f, Q (R y) := by
  rw [ae_iff]
  by_contra hn
  obtain ⟨K,hK,hc,hsmall⟩ := hA.exists_isCompact_sdiff_lt (μ := P.map S) (measure_ne_top _ _) hn
  apply hsmall.not_ge
  have hs : {y | ¬ Q (R y)} ⊆ R ⁻¹' (T '' K)ᶜ := by
    intro y hy
    rintro ⟨z,hz,he⟩
    exact hy (he ▸ hq z (hK hz))
  apply le_trans (measure_mono hs)
  rw [Measure.map_apply hf (hR (hc.image hT).measurableSet.compl),
      Measure.map_apply hS (hA.diff hc.measurableSet)]
  refine measure_mono fun x hx => ⟨ha x,?_⟩
  exact fun hh => hx ⟨S x,hh,(he x).symm⟩

end KineticCanards
