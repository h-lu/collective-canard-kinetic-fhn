module
public import Solution.ArcBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Endpoint drifts and the margin of the frozen feedback along a fixed
middle interval. Diffusivity may converge to zero. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards
open Gibbs Rise

theorem Flight.drift_endpoint {u v : ℝ} {W Q E T : ℝ → ℝ} {Z Y H : ℝ → ℝ → ℝ}
    (h : Flight u v W Q E T Z Y H) {τ : ℝ → ℝ} {z : ℝ}
    (ht : ∀ᶠ ε in 𝓝[>] 0, τ ε ∈ Icc (E ε) (T ε) ∧ Z ε (τ ε) = z) :
    Tendsto (fun ε => H ε (τ ε)) (𝓝[>] 0) (𝓝 (Q z)) := by
  have hh := (h.reference τ (ht.mono fun _ hx => hx.1)).2.add_const (Q z)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [ht] with ε hε
  simp [hε.2]

namespace Family

variable {K b Rm Dmax a R u v γ C d : ℝ} {A : Family} {hK : 128 ≤ K}

theorem expand_limit (hm : A.main K b Rm) (hb : 1/2 - 1/K < b ∧ b < 1/2)
    (hw : Tilt.Window K b Dmax Rm) (hg : A.g = Tilt.geometry K b Dmax)
    (ha : a ∈ Icc (a₀ b) (a₀ b + A.η)) (hR : R ∈ Ioc 0 Rm) (hd : 0 < d)
    (harc : A.interiorArc .middle a R u v d)
    (hs : ∀ᶠ ε in 𝓝[>] 0, A.Segment hK b Rm a ε R u v γ C d .middle)
    (hl : A.slowLimit b a u v (A.hit a R u) (A.hit a R v)) :
    ∃ c > 0, ∀ᶠ ε in 𝓝[>] 0,
      (A.cycle a ε R).expansion K b a ε c (A.hit a R u ε) (A.hit a R v ε) := by
  let q := fun ε => A.cycle a ε R
  let E := A.hit a R u
  let T := A.hit a R v
  let D₀ := A.g.star a
  have hv := hm.2.2.2.2.2.1
  obtain ⟨hs₀,he⟩ := hv.star_spec ha
  have hxf : A.g.xf = Tilt.fold K := by rw [hg]; rfl
  have hΦ : A.g.Φ = Tilt.graph K := by rw [hg]; rfl
  have hdmax : A.g.dMax = Dmax := by rw [hg]; rfl
  have hD : Tendsto (fun ε => (q ε).D) (𝓝[>] 0) (𝓝 D₀) :=
    location_limit (c := A.c) (C := A.C) (hs.mono fun _ h => h.estimates.1)
  have hf : Tendsto (fun ε => A.g.xf (q ε).D) (𝓝[>] 0) (𝓝 (A.g.xf D₀)) :=
    (hv.2.2.2.2.2.2.1.continuousOn _ hs₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hD, hs.mono fun _ h => Ioc_subset_Icc_self h.cycle.1⟩)
  have ha' : Tilt.offset K b D₀ = a := by
    unfold Geometry.af at he
    rw [hΦ,hxf] at he
    exact he
  have hf' := flight_of_passage (q := q) (E := E) (T := T) (side := .middle)
    (C := trackingFactor γ*C) (R := R) (u := u) (v := v) hK hxf ha' hD hf
    (hs.mono fun _ h => ⟨h.cycle,h.passage⟩)
  have hin := hf'.drift_endpoint (τ := E) (z := u)
    (hf'.arc.mono fun _ h => ⟨left_mem_Icc.mpr h.1.le,h.2.1⟩)
  have hout := hf'.drift_endpoint (τ := T) (z := v)
    (hf'.arc.mono fun _ h => ⟨right_mem_Icc.mpr h.1.le,h.2.2.1⟩)
  have hshape := hw.shape D₀ (hdmax ▸ hs₀)
  have hb' := b_pos hK hb.1
  have hpos (z : ℝ) (hz : z ∈ Icc u v) : 0 < Tilt.drift K b D₀ z := by
    have h₁ : d ≤ u ∧ v ≤ R-d := harc.2
    have h₂ := hshape.drift_mono hK ⟨hb',hb.2⟩
      (show (0:ℝ) ∈ Icc (-1) Rm from ⟨by norm_num,hR.1.le.trans hR.2⟩)
      (show z ∈ Icc (-1) Rm from ⟨by linarith [h₁.1,hz.1],by linarith [h₁.2,hz.2,hR.2]⟩)
      (by linarith [h₁.1,hz.1])
    rwa [Tilt.drift_zero] at h₂
  obtain ⟨ε₀,h₀⟩ := hs.exists
  have hγ := (h₀.reg (left_mem_Icc.mpr h₀.passage.2.1.le)).pos
  have hm' := margin_pos hK hγ
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  let B := fun ε => C*sqrt (ε*(q ε).D)
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by simpa [B] using (hε.mul hD).sqrt.const_mul C
  have hL : Tendsto (fun ε => ε*((1+|b|)*A.C*R)*(1/γ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hε.mul_const ((1+|b|)*A.C*R)).mul_const (1/γ)
  have hW : Tendsto (fun ε => windowError γ (B ε) (ε*((1+|b|)*A.C*R)*(1/γ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hw' := (hB.const_mul 2).add hL
    simpa [windowError] using (hB.add ((hw'.div_const γ).const_mul 2)).add (hw'.const_mul 2)
  have hu : Tendsto (fun ε => 256/γ*((3*K+2)*B ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hB.const_mul (3*K+2)).const_mul (256/γ)
  have hv' : Tendsto (fun ε => 256/γ*ε) (𝓝[>] 0) (𝓝 0) := by simpa using hε.const_mul (256/γ)
  obtain ⟨c,hc,hc'⟩ := exponent_of_duration (T := fun ε => T ε-E ε)
    hγ hl.2.2.1 hl.2.2.2
  refine ⟨c,hc,?_⟩
  filter_upwards [hs,rates_eventually hK hb'.le hγ h₀.gamma_le,
    hW.eventually (gt_mem_nhds hm'),hB.eventually (gt_mem_nhds hm'),
    hv'.eventually (gt_mem_nhds zero_lt_one),
    hin.eventually (lt_mem_nhds (hpos _ (left_mem_Icc.mpr harc.1.le))),
    hu.eventually_lt hout (hpos _ (right_mem_Icc.mpr harc.1.le)),hc']
    with ε S H hW' hB' hε' hi ho hc''
  exact S.execute H hm.2.2.2.2.1 hR.1 (le_of_lt hW') (le_of_lt hB') (le_of_lt hε') hi ho hc''

end Family
end KineticCanards
