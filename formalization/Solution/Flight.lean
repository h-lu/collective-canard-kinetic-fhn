module

public import Solution.TrackedGeometry
import Mathlib.Tactic.Ring

/-! The slow elapsed-time calculation with the very same two phases as passage. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards

theorem Cycle.passage.z_mem {g : Geometry} {q : Cycle} {side : Side}
    {K b a ε R u v C t₁ t₂ t : ℝ} (h : q.passage g side K b a ε u v t₁ t₂ C)
    (hq : q.periodic g K b a ε R) (ht : t ∈ Icc t₁ t₂) :
    q.z g t ∈ Icc u v := by
  obtain ⟨h₀,h₁,h₂,hu,hv,_⟩ := h
  have hm := hq.2.2.2.2.2.2.1.monotoneOn
  have hh : t ∈ Icc 0 q.peak := ⟨h₀.le.trans ht.1,ht.2.trans h₂.le⟩
  exact ⟨hu.symm.trans_le (hm ⟨h₀.le,(h₁.trans h₂).le⟩ hh ht.1),
    (hm hh ⟨(h₀.trans h₁).le,h₂.le⟩ ht.2).trans_eq hv⟩

theorem flight_of_passage {g : Geometry} {q : ℝ → Cycle} {side : Side}
    {K b a D₀ R u v C : ℝ} {E T : ℝ → ℝ}
    (hK : 128 ≤ K) (hxf : g.xf = Tilt.fold K)
    (ha : Tilt.offset K b D₀ = a)
    (hD : Tendsto (fun ε => (q ε).D) (𝓝[>] 0) (𝓝 D₀))
    (hf : Tendsto (fun ε => g.xf (q ε).D) (𝓝[>] 0) (𝓝 (g.xf D₀)))
    (h : ∀ᶠ ε in 𝓝[>] 0, (q ε).periodic g K b a ε R ∧
      (q ε).passage g side K b a ε u v (E ε) (T ε) C) :
    Flight u v (Tilt.reference K D₀) (Tilt.drift K b D₀) E T
      (fun ε => (q ε).z g) (fun ε t => y ((q ε).μ t))
      (fun ε t => x ((q ε).μ t) + a - b * y ((q ε).μ t)) := by
  constructor
  · filter_upwards [h] with ε hε
    have hp := hε.2
    exact ⟨hp.2.1,hp.2.2.2.1,hp.2.2.2.2.1, fun t ht =>
      ⟨hp.z_mem hε.1 ht,hε.1.hasDerivAt_y t⟩⟩
  · intro τ hτ
    have h₀ := tracks.graph_limit (τ := τ) (u := u) (v := v)
      (side := side) (b := b) (a := a) (C := C) hK hxf hD hf
      (by
        filter_upwards [h,hτ] with ε hε ht
        exact ⟨hε.1.1.1,hε.2.z_mem hε.1 ht,(hε.2.2.2.2.2.2.2 _ ht).2⟩)
    refine ⟨h₀,?_⟩
    have hd := (hf.sub_const (g.xf D₀)).sub (h₀.const_mul b)
    rw [sub_self,mul_zero,sub_zero] at hd
    apply hd.congr'
    refine Eventually.of_forall fun ε => ?_
    dsimp only
    rw [Tilt.reference_eq, Tilt.drift, ← ha]
    unfold Tilt.offset Cycle.z
    rw [hxf]
    ring

theorem location_limit {c C D₀ : ℝ} {D : ℝ → ℝ}
    (h : ∀ᶠ ε in 𝓝[>] 0, bounds c C (D ε - D₀) ε) :
    Tendsto D (𝓝[>] 0) (𝓝 D₀) := by
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl (k : ℝ) : Tendsto (fun ε => k * ε + D₀) (𝓝[>] 0) (𝓝 D₀) := by
    simpa using (hε.const_mul k).add_const D₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl c) (hl C)
    (h.mono fun _ hx => le_sub_iff_add_le.mp hx.1)
    (h.mono fun _ hx => sub_le_iff_le_add.mp hx.2)

end KineticCanards
