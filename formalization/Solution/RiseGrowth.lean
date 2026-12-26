module
public import Solution.RiseBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential amplification of arbitrarily small voltage translations.
The lower exponent suffices for the requested orbital estimate. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.Rise
open Gibbs Driven

variable {K D b ε a γ h T t R u : ℝ} {ν μ : ℝ → Law}
    {hK : 128 ≤ K} {hd : 0 < D} {X Y : ℝ → Space → Plane}

theorem flux_sub {m : ℝ} (hK : 128 ≤ K) (hd : 0 < D)
    (hf : FP K b a ε D (Ici 0) ν) (hg : FP K b a ε D (Ici 0) μ) :
    let w := Tilt.graph K D m
    let A := fun t => level K D m w (ν t) - level K D m w (μ t)
    let B := fun t => flux K D m w (ν t) - flux K D m w (μ t)
    EvolvesOn (Ici 0) A B ∧ ∀ s ≥ 0, ∀ r ≥ 0, IntervalIntegrable B volume s r := by
  have hx := flux_evolution hK hd (m := m) rfl (TimeDomain.forward 0) hf
  have hy := flux_evolution hK hd (m := m) rfl (TimeDomain.forward 0) hg
  dsimp only
  refine ⟨?_,fun s hs r hr => (hx.2 s hs r hr).sub (hy.2 s hs r hr)⟩
  intro s hs r hr
  rw [sub_sub_sub_comm, hx.1 s hs r hr,hy.1 s hs r hr,
    intervalIntegral.integral_sub (hx.2 s hs r hr) (hy.2 s hs r hr)]

namespace Pair

variable (H : Pair K b ε h ν μ X Y) (A : Rates K b ε γ)
    (hf : FP K b a ε D (Ici 0) ν) (hg : FP K b a ε D (Ici 0) μ)
    (hp : Band hK hd γ T μ) (hh : 0 < h)
    (hs : 2*h*exp (quick K*T) ≤ margin K γ)
include H A hf hg hp hh hs

theorem no_drop (ht : t ≤ T) (hc : Drop (delta ν μ) (γ/2) R u t) : False := by
  have hR : h ≤ R := H.init ▸ hc.seed
  have B := A.control hh hR
  obtain ⟨m,r,hr,hw⟩ := hp t ⟨hc.below.time,ht⟩
  have hi := flux_sub (m := m) hK hd hf hg
  have hp' {s : ℝ} (hr : s ∈ Icc 0 T) := H.keep_small A hh hs hr
  have hwt : wave (γ/2) R t ≤ 1/256 := by
    have hx := (le_abs_self _).trans ((x_bound (ν t) (μ t)).trans (hp' ⟨hc.below.time,ht⟩))
    change delta ν μ t ≤ _ at hx
    linarith [hc.end_eq,A.num]
  have ht' {s : ℝ} (hs : s ∈ Icc u t) : s ∈ Icc 0 t := ⟨hc.start.1.trans hs.1,hs.2⟩
  apply hc.impossible A.positive B.pos hi.1 hi.2
  · intro s hst hlen
    have hs' := ht' hst
    have hu := (band_sensitivity hr (hw s hs' hlen) (hp' ⟨hs'.1,hst.2.trans ht⟩)).1
    exact level_compare hK hd rfl (H.first s hs'.1) (H.second s hs'.1)
      (fun z => (H.gap z).basic_x B (hc.below.sub hs')) (wave_pos B.pos _ _).le
      ((wave_le B.growth B.pos hst.2).trans hwt) hu
  · intro s hst hlen
    have hs' := ht' hst
    have hm := hw s hs' hlen
    have hu := (band_sensitivity hr hm (hp' ⟨hs'.1,hst.2.trans ht⟩)).2
    have hW := (wave_pos B.pos (γ/2) s).le
    exact (A.flux hW (hc.above s hst) hu hm).trans (flux_diff hK hd rfl
      (H.first s hs'.1) (H.second s hs'.1)
      (fun z => (H.gap z).basic_x B (hc.below.sub hs'))
      (fun z => (H.gap z).sharp_y B (hc.below.sub hs')) hW)

theorem growth (hT : 0 ≤ T) :
    ∃ W, exp (γ/2*T)*h ≤ W ∧ W ≤ 1/256 ∧ W/8 ≤ delta ν μ T ∧
      |y (ν T)-y (μ T)| ≤ 8*ε/γ*W ∧
      ∀ z, |X T z 0 - Y T z 0| ≤ 2*W := by
  have h₀ := H.init.symm ▸ hh
  rcases select_drop H.continuous h₀ hT (γ/2) with ⟨R,hR,hu,hl⟩ | ⟨R,u,t,ht,hc⟩
  · rw [H.init] at hR
    have B := A.control hh hR
    have hx := (le_abs_self _).trans ((x_bound (ν T) (μ T)).trans
      (H.keep_small A hh hs (right_mem_Icc.mpr hT)))
    change delta ν μ T ≤ _ at hx
    exact ⟨wave (γ/2) R T,by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hR (exp_pos _).le,
      by linarith [A.num],hl,compare_recovery (H.first T hT) (H.second T hT)
        (fun z => (H.gap z).sharp_y B hu),fun z => (H.gap z).basic_x B hu⟩
  exact (H.no_drop A hf hg hp hh hs ht hc).elim

end Pair
end KineticCanards.Rise
