module
public import Solution.WindowVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One uniform selection of the tracking constants and the two phases
for both sides of the rise. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.Family
open Gibbs Rise

variable {K b Rm Dmax a ε R u v γ C d : ℝ} {A : Family} {hK : 128 ≤ K} {side : Side}

structure Segment (A : Family) {K : ℝ} (hK : 128 ≤ K)
    (b Rm a ε R u v γ C d : ℝ) (side : Side) : Prop where
  radius : R ∈ A.radii Rm ε
  cycle : (A.cycle a ε R).periodic A.g K b a ε R
  estimates : A.estimates a ε R
  passage : (A.cycle a ε R).passage A.g side K b a ε u v (A.hit a R u ε)
    (A.hit a R v ε) (trackingFactor γ*C)
  regular : ∀ m, m-A.g.xf (A.cycle a ε R).D ∈ Icc u v →
    Regular side K (A.cycle a ε R).D m γ (d/6)
  profile : let q := A.cycle a ε R
    ∀ hd : 0 < q.D, ∀ s ∈ Icc (A.hit a R u ε) (A.hit a R v ε),
      W₂ (q.μ s) (base hK hd (x (q.μ s))) ≤ C*sqrt (ε*q.D)

theorem segments (hm : A.main K b Rm) (hK : 128 ≤ K)
    (hb : 1/2 - 1/K < b ∧ b < 1/2) (hw : Tilt.Window K b Dmax Rm)
    (hg : A.g = Tilt.geometry K b Dmax) (hp : A.profile hK b Rm) (hd : 0 < d) :
    ∃ γ > 0, ∃ C > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ a ∈ Icc (a₀ b) (a₀ b + A.η),
      ∀ R ∈ Ioc 0 Rm, ∀ side : Side, ∀ u v : ℝ, A.interiorArc side a R u v d →
        A.Segment hK b Rm a ε R u v γ C d side := by
  obtain ⟨γ,hγ,hs⟩ := hw.regular_arcs hK hg hd
  obtain ⟨C,hC,hprof⟩ := hp d hd
  have hb' := (b_pos hK hb.1).le
  have hdmax : A.g.dMax = Dmax := by rw [hg]; rfl
  have hxf : A.g.xf = Tilt.fold K := by rw [hg]; rfl
  refine ⟨γ,hγ,C,hC,?_⟩
  filter_upwards [hprof,hm.all_arc_heights hw hg hK hd,Ioo_mem_nhdsGT hm.2.1,
    uniform_error (E := Dmax) hC hγ (by positivity : 0 < d/6)]
    with ε hp' ha' hε hbound
  intro a ha R hR s u v hA
  obtain ⟨hR',hu,hv⟩ := ha' a ha R hR s u v hA
  obtain ⟨hq,he⟩ := hm.periodic_estimates ha hε hR'
  let q := A.cycle a ε R
  have hD : q.D ∈ Ioc 0 Dmax := hdmax ▸ hq.1
  have hstar : A.g.star a ∈ Icc 0 Dmax := hdmax ▸ (hm.2.2.2.2.2.1.star_spec ha).1
  have hr (m : ℝ) (hz : m-A.g.xf q.D ∈ Icc u v) : Regular s K q.D m γ (d/6) :=
    hs _ (Ioc_subset_Icc_self hD) a R u v m s hstar hR hA (hxf ▸ hz)
  have H := hp' a ha R hR' s u v hA
  have hpass : q.passage A.g s K b a ε u v (A.hit a R u ε) (A.hit a R v ε)
      (trackingFactor γ*C) := by
    apply hq.passage_of_tracking hA.1 hu hv (kinetic_fast_flow hK hb' a hD.1.le).1
    intro t ht hz
    exact track_both hK hD.1 hb' a (hr _ hz) (hbound _ hD.2) (H hD.1 t ht hz)
  refine ⟨hR',hq,he,hpass,hr,?_⟩
  intro _ hd' t ht
  exact H hd' t ⟨hpass.1.le.trans ht.1,ht.2.trans hpass.2.2.1.le⟩ (hpass.z_mem hq ht)

namespace Segment
variable (S : A.Segment hK b Rm a ε R u v γ C d side)
include S

theorem reg {t : ℝ} (ht : t ∈ Icc (A.hit a R u ε) (A.hit a R v ε)) :
    Regular side K (A.cycle a ε R).D (x ((A.cycle a ε R).μ t)) γ (d/6) :=
  S.regular _ (S.passage.z_mem S.cycle ht)

theorem gamma_le : γ ≤ 1/2 := (S.reg (left_mem_Icc.mpr S.passage.2.1.le)).small

theorem range {t : ℝ} (ht : t ∈ Icc (A.hit a R u ε) (A.hit a R v ε)) :
    t ∈ Ioo 0 (A.cycle a ε R).peak :=
  ⟨S.passage.1.trans_le ht.1,ht.2.trans_lt S.passage.2.2.1⟩

end Segment
end KineticCanards.Family
