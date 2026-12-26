module
public import Solution.Synchronization
public import Solution.BaseAssembly
public import Solution.Contrast
import Mathlib.Tactic.Linarith

/-! The frozen fibre results with the weak flow and synchronous coupling
discharged. Both conclusions use the precise dynamical definitions in
the frozen source. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards

variable {K D b a ε C m γ r Rm Dmax : ℝ} {s : Side} {μ : Law}

theorem Gibbs.fibre_dynamics {ζ : Measure ℝ} [IsProbabilityMeasure ζ]
    (hζ : MemLp id 2 ζ) (hK : 128 ≤ K) (hd : 0 < D) (hb : 0 ≤ b) (a : ℝ)
    (h : Regular s K D m γ r) (hs : 4*spread ζ (Tilt.graph K D m) ≤ γ*r) :
    ∃ q : Law, recovery q = ζ ∧ conditionalGibbs K D q ∧ FP K b a 0 D univ (fun _ => q) ∧
      |x q-m| + W₂ q (base hK hd m) ≤ (2 + 3/(γ/2)) * spread ζ (Tilt.graph K D m) ∧
      (s = .left → attracting K b a D q) ∧ (s = .middle → unstableInFibre K b a D q) := by
  obtain ⟨q,hr,hg,hf,hb',he⟩ := close_fibre hζ hK hd b a h hs
  have hx := fixed_of_conditional hK hd hg
  rw [hr] at hx
  have hi := identify hK hd hζ hr hg
  have H : Fast.Sync hK hd b a := fast_sync hK hd hb a
  refine ⟨q,hr,hg,hf,he,?_,?_⟩
  · rintro rfl
    rw [hi]
    exact H.attracting_left hζ hb' hx ⟨half_pos h.pos,by linarith [h.small]⟩ (half_pos h.radius)
  · rintro rfl
    rw [hi]
    exact H.unstable_middle hζ hb' hx (half_pos h.pos)
      (kinetic_fast_flow hK hb a hd.le).1 (half_pos h.radius)

theorem Gibbs.track_both (hK : 128 ≤ K) (hd : 0 < D) (hb : 0 ≤ b) (a : ℝ)
    (h : Regular s K D m γ r) (hs : 4 * (C * Real.sqrt (ε*D)) ≤ γ*r)
    (hμ : W₂ μ (base hK hd m) ≤ C * Real.sqrt (ε*D)) :
    tracks s K b a ε D (trackingFactor γ*C) μ (recovery μ) ∧
    tracks s K b a ε D (trackingFactor γ*C) μ (Measure.dirac (y μ)) :=
  both_fibres (fast_sync hK hd hb a) (kinetic_fast_flow hK hb a hd.le).1 h hs hμ

theorem Family.fast_of_profile_growth {A : Family} (hm : A.main K b Rm)
    (hK : 128 ≤ K) (hb : 1/2 - 1/K < b ∧ b < 1/2)
    (hw : Tilt.Window K b Dmax Rm) (hg : A.g = Tilt.geometry K b Dmax)
    (hprof : A.profile hK b Rm)
    (hgrowth : ∀ a ∈ Icc (a₀ b) (a₀ b + A.η), ∀ R ∈ Ioc 0 Rm,
      ∀ u v : ℝ, 0 < u → u < v → v < R → ∃ c > 0, ∀ᶠ ε in 𝓝[>] 0,
        (A.cycle a ε R).expansion K b a ε c (A.hit a R u ε) (A.hit a R v ε)) :
    A.fast K b Rm :=
  fast_of_profile hm hK hb hw hg
    (fun _ hd a _ => (kinetic_fast_flow hK (b_pos hK hb.1).le a hd.1.le).1)
    (fun _ hd _ a _ => fast_sync hK hd (b_pos hK hb.1).le a) hprof hgrowth

end KineticCanards
