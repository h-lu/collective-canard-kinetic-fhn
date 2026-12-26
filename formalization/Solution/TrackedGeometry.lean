module
public import Solution.ScalarGibbs
public import Solution.Elapsed
public import Solution.RecoveryMean
public import Solution.Orbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Consequences of the Dirac target in the tracking estimate. No choice
of a root as a continuous function of the law is needed.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards

theorem tracks.near_graph {side : Side} {K b a ε D C : ℝ} {μ : Law}
    (ht : tracks side K b a ε D C μ (Measure.dirac (y μ)))
    (hK : 128 ≤ K) (hd : 0 < D) :
    ∃ m, |m - x μ| ≤ C * Real.sqrt (ε * D) ∧ y μ = Tilt.graph K D m := by
  obtain ⟨q,hq,_,hg,hw,_⟩ := ht
  exact ⟨x q,(x_bound _ _).trans (by rwa [w₂_comm]), hg.graph_dirac hK hd hq⟩

theorem Tilt.graph_continuous {K : ℝ} (hK : 128 ≤ K) :
    Continuous (fun p : ℝ × ℝ => graph K p.1 p.2) := by
  have h := (signedGraph_smooth hK).continuous
  unfold graph
  fun_prop

theorem tracks.graph_limit {side : Side} {K b a C D₀ u v : ℝ} {q : ℝ → Cycle}
    {τ : ℝ → ℝ} {g : Geometry}
    (hK : 128 ≤ K) (hxf : g.xf = Tilt.fold K)
    (hD : Tendsto (fun ε => (q ε).D) (𝓝[>] 0) (𝓝 D₀))
    (hf : Tendsto (fun ε => g.xf (q ε).D) (𝓝[>] 0) (𝓝 (g.xf D₀)))
    (ht : ∀ᶠ ε in 𝓝[>] 0, 0 < (q ε).D ∧ (q ε).z g (τ ε) ∈ Icc u v ∧
      tracks side K b a ε (q ε).D C ((q ε).μ (τ ε)) (Measure.dirac (y ((q ε).μ (τ ε))))) :
    Tendsto (fun ε => y ((q ε).μ (τ ε)) - Tilt.reference K D₀ ((q ε).z g (τ ε)))
      (𝓝[>] 0) (𝓝 0) := by
  let P := fun ε => (q ε).μ (τ ε)
  let z := fun ε => (q ε).z g (τ ε)
  obtain ⟨m,hm⟩ := eventually_witness (p := fun ε r =>
    |r - x (P ε)| ≤ C * Real.sqrt (ε * (q ε).D) ∧ y (P ε) = Tilt.graph K (q ε).D r)
    (ht.mono fun _ h => h.2.2.near_graph hK h.1)
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim := (hε.mul hD).sqrt.const_mul C
  simp only [zero_mul,Real.sqrt_zero,mul_zero] at hlim
  have hδ : Tendsto (fun ε => m ε - x (P ε)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    exact hm.mono fun ε h => h.1
  have hshift : Tendsto (fun ε => m ε - z ε) (𝓝[>] 0) (𝓝 (Tilt.fold K D₀)) := by
    rw [← hxf]
    have h := hδ.add hf
    rw [zero_add] at h
    apply h.congr'
    exact Eventually.of_forall fun ε => by simp [z,P,Cycle.z]; ring
  let F := fun p : (ℝ × ℝ) × ℝ => Tilt.graph K p.1.1 (p.1.2 + p.2) -
    Tilt.reference K D₀ p.2
  have hc : Continuous F := by
    have h := Tilt.graph_continuous hK
    exact (h.comp (continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd))).sub
      (h.comp (continuous_const.prodMk (continuous_const.add continuous_snd)))
  have hl := tendsto_on_compact (F := F) (v := z) (c := 0) isCompact_Icc hc
    (fun s _ => sub_self _) (hD.prodMk_nhds hshift) (ht.mono fun _ h => h.2.1)
  refine hl.congr' ?_
  filter_upwards [hm] with ε hε'
  change F (_,_) = y (P ε) - _
  simp [F,hε'.2,z]

end KineticCanards
