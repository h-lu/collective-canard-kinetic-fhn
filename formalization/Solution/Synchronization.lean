module
public import Solution.CommonDriver
import Mathlib.Tactic.Linarith

/-! Synchronous comparison for all couplings in the frozen law space,
including couplings presented on an arbitrary auxiliary probability space. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KineticCanards
namespace Driven
open Wiener

theorem map_marginal {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure α} {Q : Measure γ} {F : α → β} {g : β → γ}
    (hF : Measurable F) (hg : Measurable g) (he : MeasurePreserving (g ∘ F) P Q) :
    MeasurePreserving g (P.map F) Q := ⟨hg,(Measure.map_map hg hF).trans he.map_eq⟩

variable {K b a D u t : ℝ} {α : Type} [MeasurableSpace α] {P₀ : Measure α}
  [IsProbabilityMeasure P₀] {X Y : α → Plane}

def paired (h : Range K b 0) (a D : ℝ) (m l : Signal) (t : ℝ)
    (X Y : α → Plane) (z : α × Ω) :=
  (z.1,state h a m (X z.1) (noise D z.2) t,state h a l (Y z.1) (noise D z.2) t)

theorem double_cont {F G : Plane × Signal → Plane} (hf : Continuous F) (hg : Continuous G) :
    Continuous (fun z : (Plane × Plane) × Signal => (z.1,F (z.1.1,z.2),G (z.1.2,z.2))) :=
  continuous_fst.prodMk ((hf.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
    (hg.comp (continuous_fst.snd.prodMk continuous_snd)))

theorem paired_gap (h : Range K b 0) (a D : ℝ) (m : Signal) (n : ℝ) (ht : u ≤ t)
    {M : ℝ → ℝ} (hm : ∀ v ≥ u, m (v-u) = M v)
    (hx : Measurable X) (hy : Measurable Y)
    (hf : Measurable (paired h a D m (ContinuousMap.const ℝ n) (t-u) X Y)) :
    ∀ᵐ z ∂(P₀.prod P).map (paired h a D m (ContinuousMap.const ℝ n) (t-u) X Y),
      Fast.Gap K M n u t (X z.1) (Y z.1) z.2.1 z.2.2 := by
  let l := ContinuousMap.const ℝ n
  let S := fun z : α × Ω => ((X z.1,Y z.1),noise D z.2)
  let T := fun z : (Plane × Plane) × Signal =>
    (z.1,state h a m z.1.1 z.2 (t-u),state h a l z.1.2 z.2 (t-u))
  let R := fun z : α × Plane × Plane => ((X z.1,Y z.1),z.2)
  let Q := fun z : (Plane × Plane) × Plane × Plane =>
    Fast.Gap K M n u t z.1.1 z.1.2 z.2.1 z.2.2
  have hS : Measurable S := ((hx.prodMk hy).comp measurable_fst).prodMk
    ((measurable_noise D).comp measurable_snd)
  have hT : Continuous T := by
    have hu := sub_nonneg.mpr ht
    have hh := double_cont (state_input_continuous h a m hu) (state_input_continuous h a l hu)
    exact hh
  have hR : Measurable R := ((hx.prodMk hy).comp measurable_fst).prodMk measurable_snd
  have hq (z : (Plane × Plane) × Signal) (_ : z ∈ univ) : Q (T z) :=
    path_gap h a m z.1.1 z.2 z.1.2 n ht hm
  have he (z : α × Ω) : R (paired h a D m (ContinuousMap.const ℝ n) (t-u) X Y z) = T (S z) := rfl
  have hh := ae_of_compact_lift (P := P₀.prod P) (Q := Q) hf hS hT hR he
    MeasurableSet.univ (fun _ => mem_univ _) hq
  unfold Q R at hh
  exact hh

end Driven
open Driven Wiener

theorem fast_sync {K D b : ℝ} (hK : 128 ≤ K) (hd : 0 < D) (hb : 0 ≤ b) (a : ℝ) :
    Fast.Sync hK hd b a := by
  intro ν hf u t hu ht ζ _ hζ n α _ P₀ _ X Y hX hY
  have h : Driven.Range K b 0 := ⟨hK,hb,le_rfl,zero_le_one⟩
  obtain ⟨m,hm,he⟩ := restart_representation h hd.le hf (TimeDomain.forward 0)
    (Ici_subset_Ici.mpr hu)
  let l := ContinuousMap.const ℝ n
  let F := paired h a D m l (t-u) X Y
  have ht' := sub_nonneg.mpr ht
  have hx := endpoint_map h a hd.le m hX ht' (he t ht)
  have hy := endpoint_map h a hd.le l hY ht' (stationary_endpoint h hK hd a n hζ ht')
  have hF : Measurable F := measurable_fst.prodMk (hx.measurable.prodMk hy.measurable)
  refine ⟨(P₀.prod P).map F,inferInstance,?_,?_,?_,?_⟩
  · exact map_marginal hF measurable_fst measurePreserving_fst
  · exact map_marginal hF measurable_snd.fst hx
  · exact map_marginal hF measurable_snd.snd hy
  · exact paired_gap h a D m n ht hm hX.measurable hY.measurable hF

end KineticCanards
