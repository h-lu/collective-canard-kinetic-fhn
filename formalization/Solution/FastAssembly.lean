module

public import Solution.ArcRange
public import Solution.Transverse

/-!
Quantifier order in Theorem 1.2. The growth exponent and final shrinking
are local to one middle interval. Only the tracking estimate must be
uniform before choosing the offset, the radius and the two heights.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Family

variable {A : Family} {K b Rm Dmax : ℝ}

def hit (A : Family) (a R u ε : ℝ) := (A.cycle a ε R).entry A.g u

theorem fast_of_tracking (hm : A.main K b Rm)
    (hK : 128 ≤ K) (hb : 1/2 - 1/K < b ∧ b < 1/2)
    (hw : Tilt.Window K b Dmax Rm) (hg : A.g = Tilt.geometry K b Dmax)
    (hfast : ∀ D ∈ Ioc (0:ℝ) Dmax, ∀ a ∈ Icc (a₀ b) (a₀ b + A.η), wellPosed K b a 0 D)
    (htrack : ∀ d : ℝ, 0 < d → ∃ C > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ a ∈ Icc (a₀ b) (a₀ b + A.η), ∀ R ∈ A.radii Rm ε, ∀ side : Side, ∀ u v : ℝ,
      A.interiorArc side a R u v d →
      let q := A.cycle a ε R
      ∀ t ∈ Icc 0 q.peak, q.z A.g t ∈ Icc u v →
        tracks side K b a ε q.D C (q.μ t) (recovery (q.μ t)) ∧
        tracks side K b a ε q.D C (q.μ t) (Measure.dirac (y (q.μ t))))
    (hgrowth : ∀ a ∈ Icc (a₀ b) (a₀ b + A.η), ∀ R ∈ Ioc 0 Rm,
      ∀ u v : ℝ, 0 < u → u < v → v < R → ∃ c > 0, ∀ᶠ ε in 𝓝[>] 0,
        (A.cycle a ε R).expansion K b a ε c (A.hit a R u ε) (A.hit a R v ε)) :
    A.fast K b Rm := by
  intro d hd
  obtain ⟨C,hC,H⟩ := htrack d hd
  obtain ⟨e,he,he'⟩ := small_right hm.2.1
    ((hm.all_arc_heights hw hg hK hd).and H)
  refine ⟨C,hC,e,he,fun a ha R hR side u v huv => ?_⟩
  have hp : ∀ ε ∈ Ioo 0 e, R ∈ A.radii Rm ε ∧
      (A.cycle a ε R).passage A.g side K b a ε u v (A.hit a R u ε) (A.hit a R v ε) C := by
    intro ε hε
    obtain ⟨hεR,hu,hv⟩ := (he' ε hε).1 a ha R hR side u v huv
    have hq := (hm.periodic_estimates ha (Ioo_subset_Ioo_right he.2 hε) hεR).1
    have hdmax : A.g.dMax = Dmax := by rw [hg]; rfl
    refine ⟨hεR,hq.passage_of_tracking huv.1 hu hv ?_ ((he' ε hε).2 a ha R hεR side u v huv)⟩
    exact hfast _ (hdmax ▸ hq.1) a ha
  have hl := slow_of_passage (E := A.hit a R u) (T := A.hit a R v) (C := C)
    hK hb hm hw hg ha hR hd huv (eventually_of_mem (Ioo_mem_nhdsGT he.1) hp)
  refine ⟨_,_,hl,hp,?_⟩
  rintro rfl
  have h' : d ≤ u ∧ v ≤ R-d := huv.2
  obtain ⟨c,hc,hg'⟩ := hgrowth a ha R hR u v (hd.trans_le h'.1) huv.1
    (h'.2.trans_lt (sub_lt_self _ hd))
  exact ⟨c,hc,small_right he.1 hg'⟩

end KineticCanards.Family
