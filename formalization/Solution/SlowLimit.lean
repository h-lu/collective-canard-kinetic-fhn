module
public import Solution.Flight

/-!
For the stationary geometry proved in Solution.Geometry, the slow-limit
clause of an arc follows from the branch bounds and the tracked passage.
The statement includes both sides and the endpoint D* = 0.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards

theorem Geometry.valid.star_spec {K b Rm η a : ℝ} {g : Geometry}
    (hg : g.valid K b Rm η) (ha : a ∈ Icc (a₀ b) (a₀ b + η)) :
    g.star a ∈ Icc 0 g.dMax ∧ g.af b (g.star a) = a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hinv⟩ := hg
  have h := hinv a ha
  exact ⟨h.1,(h.2 _ h.1).mpr rfl⟩

namespace Family

theorem main.periodic_estimates {A : Family} {K b Rm a ε R : ℝ}
    (h : A.main K b Rm) (ha : a ∈ Icc (a₀ b) (a₀ b + A.η)) (hε : ε ∈ Ioo 0 A.ε₀)
    (hR : R ∈ A.radii Rm ε) :
    (A.cycle a ε R).periodic A.g K b a ε R ∧ A.estimates a ε R := by
  have hc := (h.2.2.2.2.2.2 a ha ε hε).2.2.2.2 R hR
  exact ⟨hc.2.1,hc.2.2.1⟩

theorem slow_of_passage {A : Family} {K b Rm Dmax a R u v d C : ℝ}
    {side : Side} {E T : ℝ → ℝ} (hK : 128 ≤ K) (hb : 1/2 - 1/K < b ∧ b < 1/2)
    (hm : A.main K b Rm) (hw : Tilt.Window K b Dmax Rm) (hg : A.g = Tilt.geometry K b Dmax)
    (ha : a ∈ Icc (a₀ b) (a₀ b + A.η)) (hR : R ∈ Ioc 0 Rm)
    (hd : 0 < d) (harc : A.interiorArc side a R u v d)
    (hp : ∀ᶠ ε in 𝓝[>] 0, R ∈ A.radii Rm ε ∧
      (A.cycle a ε R).passage A.g side K b a ε u v (E ε) (T ε) C) :
    A.slowLimit b a u v E T := by
  let q := fun ε => A.cycle a ε R
  let D₀ := A.g.star a
  have hv := hm.2.2.2.2.2.1
  obtain ⟨hs,he⟩ := hv.star_spec ha
  have hxf : A.g.xf = Tilt.fold K := by rw [hg]; rfl
  have hΦ : A.g.Φ = Tilt.graph K := by rw [hg]; rfl
  have hdmax : A.g.dMax = Dmax := by rw [hg]; rfl
  have hL : A.g.L = Tilt.landing K := by rw [hg]; rfl
  have hs' : D₀ ∈ Icc 0 Dmax := hdmax ▸ hs
  have hshape := hw.shape D₀ hs'
  have hside := (hshape.onSide_of_interiorArc hK hR hd (by rw [hL]) harc).1
  have hb' := And.intro (b_pos hK hb.1) hb.2
  have hRm := hR.1.trans_le hR.2
  have hsign := hshape.sign hK hb' hRm hside
  obtain ⟨hi,hpos⟩ := hshape.integral_pos hK hb' hRm hside
  have hlim : ∀ᶠ ε in 𝓝[>] 0, (q ε).periodic A.g K b a ε R ∧ A.estimates a ε R := by
    filter_upwards [hp, Ioo_mem_nhdsGT hm.2.1] with ε hε he'
    exact hm.periodic_estimates ha he' hε.1
  have hD : Tendsto (fun ε => (q ε).D) (𝓝[>] 0) (𝓝 D₀) :=
    location_limit (c := A.c) (C := A.C) (hlim.mono fun _ h => h.2.1)
  have hd' : ∀ᶠ ε in 𝓝[>] 0, (q ε).D ∈ Icc 0 A.g.dMax :=
    hlim.mono fun _ h => Ioc_subset_Icc_self h.1.1
  have hf : Tendsto (fun ε => A.g.xf (q ε).D) (𝓝[>] 0) (𝓝 (A.g.xf D₀)) :=
    (hv.2.2.2.2.2.2.1.continuousOn _ hs).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hD,hd'⟩)
  have he' : Tilt.offset K b D₀ = a := by
    unfold Geometry.af at he
    rw [hΦ,hxf] at he
    exact he
  have hflight := flight_of_passage (E := E) (T := T) (side := side) (C := C)
    (R := R) (u := u) (v := v) hK hxf he' hD hf
    ((hlim.and hp).mono fun _ h => ⟨h.1.1,h.2.2⟩)
  have hh := hflight.elapsed hside.1 (Tilt.reference_deriv hK D₀)
    (hshape.reference_injOn hK hside) (Tilt.drift_continuous hK b D₀)
    (fun z hz => (hsign z hz).1) hi
  have hφ : A.g.phi D₀ = Tilt.rise K D₀ := by
    ext z
    rw [Geometry.phi,hΦ,hxf]
    rfl
  have hdφ : deriv (A.g.phi D₀) = Tilt.tangent K D₀ := by
    rw [hφ]
    exact funext fun z => (Tilt.rise_deriv hK _ z).deriv
  unfold slowLimit
  dsimp only
  rw [hdφ,hφ]
  exact ⟨hsign,hi,hpos,hh⟩

end Family
end KineticCanards
