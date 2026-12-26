module
public import Solution.FittedAmplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Joint continuity of the period and the time-rescaled path, including the boundary. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Circuit
open Variance Speed Passage Passage.Stage Response
open EvenDescent (right right_smooth right_deriv)


variable {K b Rm L A ρ s t : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d e : ℝ} {j : Stage} {n : ℕ} {J I : Drive}

namespace Fit
variable {B C M S N c a ε D E σ : ℝ} {U V : Peaks}

open Branch (slab broad)
theorem continuous_period {E : Type*} [TopologicalSpace E] (Z : E → Lap) (S : Set E)
    (ha : ∀ p ∈ S, (Z p).Closed)
    (hb : ∀ p ∈ S, ∃ g : E → ℝ, Tendsto g (𝓝[S] p) (𝓝 0) ∧
      ∀ᶠ i in 𝓝[S] p, (Z i).Closed ∧ (Z i).Nearby (Z p) (g i)) :
    ContinuousOn (fun p => (Z p).cycle.P) S := by
  intro p hp
  obtain ⟨g,hg,hh⟩ := hb p hp
  exact Lap.period_limit (Z := Z) (ha p hp).toValid hg
    (hh.mono fun _ hi => ⟨hi.1.toValid,hi.2⟩)

namespace Region
variable (H : Region P ρ B h r M c C N)
include H

variable {D' R' w : ι → ℝ}

theorem nearby_limit (hD : D ∈ slab K b (h^2) (r^2)) (hR : R ∈ broad M (r^2))
    (hd : Tendsto D' l (𝓝 D)) (hr : Tendsto R' l (𝓝 R))
    (hm : ∀ᶠ i in l, D' i ∈ slab K b (h^2) (r^2) ∧ R' i ∈ broad M (r^2)) :
    ∃ g : ι → ℝ, Tendsto g l (𝓝 0) ∧
      ∀ᶠ i in l, (lap P ρ r (D' i) (R' i)).Closed ∧
        (lap P ρ r (D' i) (R' i)).Nearby (lap P ρ r D R) (g i) := by
  have hp := (H.radius hR).1
  refine ⟨fun i => C*(|√(D' i)-√D| + |R' i-R|/R),?_,?_⟩
  · simpa using (((hd.sqrt.sub_const (√D)).abs.add
      ((hr.sub_const R).abs.div_const R)).const_mul C)
  filter_upwards [hm,hr.eventually (Icc_mem_nhds (half_lt_self hp)
    (show R < 2*R by linarith))] with i hi hh
  exact ⟨(H.fixed hi.1 hi.2).closed,H.nearby hi.1 hD hi.2 hR hh⟩

theorem period :
    ContinuousOn (fun p : ℝ × ℝ => ((model P ρ r).cycle p.1 p.2).P)
      (slab K b (h^2) (r^2) ×ˢ broad M (r^2)) := by
  let S := slab K b (h^2) (r^2) ×ˢ broad M (r^2)
  simp only [model]
  refine continuous_period (fun i : ℝ × ℝ => lap P ρ r i.1 i.2) S (fun _ hi =>
    (H.fixed hi.1 hi.2).closed) ?_
  intro p hp
  have h : Tendsto id (𝓝[S] p) (𝓝 p) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hm : ∀ᶠ q in 𝓝[S] p, q ∈ S := self_mem_nhdsWithin
  exact H.nearby_limit hp.1 hp.2 h.fst_nhds h.snd_nhds
    (hm.mono fun _ hi => ⟨hi.1,hi.2⟩)

theorem path :
    ContinuousOn (model P ρ r).path
      (slab K b (h^2) (r^2) ×ˢ broad M (r^2) ×ˢ Icc (0:ℝ) 1) := by
  let S := slab K b (h^2) (r^2) ×ˢ broad M (r^2) ×ˢ Icc (0:ℝ) 1
  intro p hp
  have h : Tendsto id (𝓝[S] p) (𝓝 p) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hm : ∀ᶠ q in 𝓝[S] p, q ∈ S := self_mem_nhdsWithin
  obtain ⟨g,hg,hh⟩ := H.nearby_limit hp.1 hp.2.1 h.fst_nhds h.snd_nhds.fst_nhds
    (hm.mono fun _ hi => ⟨hi.1,hi.2.1⟩)
  exact Lap.phase_limit (H.fixed hp.1 hp.2.1).closed hg hh h.snd_nhds.snd_nhds
    (hm.mono fun _ hi => hi.2.2)

theorem excursions : Branch.Excursions K b (h^2) M (r^2) c N (model P ρ r) where
  drift _ hD _ hR := (H.fixed hD hR).data.drift
  coarse _ hD _ hE _ hR := H.coarse hD hE hR
  shape _ hD _ hR := (H.fixed hD hR).shape _
  period := H.period
  path := H.path
  amp _ hD _ hR := H.amp hD hR
  ampR _ hD _ hR _ hS := H.ampR hD hR hS
  ampD _ hD _ hE _ hR := H.ampD hD hE hR
  near _ hD _ hR hK hd _ ht := H.near hD hR hK hd ht
  rise _ hD _ hR hK hd _ ht := H.rise hD hR hK hd ht
  history _ hD _ hR := H.history hD hR

end Region
end Fit
end KineticCanards.Circuit
