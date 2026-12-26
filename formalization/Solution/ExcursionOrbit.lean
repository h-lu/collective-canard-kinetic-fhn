module
public import Solution.HistoryInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Chaining weak solutions by forward uniqueness. Only a finite number
of excursions is used in any forward instability test. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace KineticCanards
variable {K b a ε D R : ℝ} {q : Cycle} {g : Geometry} {p p' p'' : Law}

/-- Exact forward reachability at some strictly positive time. -/
def Reaches (K b a ε D : ℝ) (p p' : Law) : Prop :=
  ∃ ν : ℝ → Law, ν 0 = p ∧ FP K b a ε D (Ici 0) ν ∧ ∃ t > 0, ν t = p'

theorem forward_eq (hw : wellPosed K b a ε D) {μ ν : ℝ → Law}
    (hf : FP K b a ε D (Ici 0) μ) (hg : FP K b a ε D (Ici 0) ν)
    (he : μ 0 = ν 0) : EqOn μ ν (Ici 0) := by
  obtain ⟨σ,_,_,hu⟩ := hw (ν 0)
  exact (hu μ he hf).trans (hu ν rfl hg).symm

theorem Reaches.trans (h : Reaches K b a ε D p p') (hw : wellPosed K b a ε D)
    (h' : Reaches K b a ε D p' p'') : Reaches K b a ε D p p'' := by
  obtain ⟨μ,h₀,hf,t,ht,he⟩ := h
  obtain ⟨ν,h₁,hg,s,hs,he'⟩ := h'
  have hr := hf.restart (.forward 0) (Ici_subset_Ici.mpr ht.le)
  have hh := forward_eq hw hr hg (by simpa using he.trans h₁.symm)
  exact ⟨μ,h₀,hf,s+t,add_pos hs ht,(hh (mem_Ici.mpr hs.le)).trans he'⟩

namespace Cycle.periodic
variable (hq : q.periodic g K b a ε R)
include hq

theorem x_le_peak {s : ℝ} (hs : s ∈ Icc 0 q.P) : x (q.μ s) ≤ x (q.μ q.peak) := by
  have he : q.z g s ≤ q.z g q.peak := by
    rcases le_total s q.peak with h|h
    · exact hq.2.2.2.2.2.2.1.monotoneOn ⟨hs.1,h⟩ (right_mem_Icc.mpr hq.2.1.1.le) h
    · exact hq.2.2.2.2.2.2.2.antitoneOn (left_mem_Icc.mpr hq.2.1.2.le) ⟨h,hs.2⟩ h
  exact (sub_le_sub_iff_right _).mp he

theorem peak_escape (p : Law) : x p - x (q.μ q.peak) ≤ q.distance p := by
  obtain ⟨s,hs,he⟩ := hq.min_phase p
  rw [he]
  exact (sub_le_sub_left (hq.x_le_peak hs) _).trans ((le_abs_self _).trans (x_bound _ _))

theorem orbit_preserved (hw : wellPosed K b a ε q.D) (hr : Reaches K b a ε q.D p p')
    (hp : q.distance p ≤ 0) : q.distance p' ≤ 0 := by
  obtain ⟨u,hu,he⟩ := hq.min_phase p
  have hh := w₂_eq_zero.mp (he.symm.trans_le hp |>.antisymm (w₂_nonneg _ _))
  obtain ⟨ν,h₀,hf,t,ht,h₁⟩ := hr
  have hg := hq.2.2.2.1.restart .entire (subset_univ (Ici u))
  have hv := forward_eq hw hf hg (by simpa using h₀.trans hh)
  obtain ⟨v,hv',he'⟩ := hq.2.2.1.exists_mem_Ico₀ hq.period_pos (t+u)
  have hx : p' = q.μ v := h₁.symm.trans ((hv (mem_Ici.mpr ht.le)).trans he')
  rw [hx]
  exact (q.distance_le _ (Ico_subset_Icc_self hv')).trans_eq (w₂_self _)

theorem unstable_chain (hw : wellPosed K b a ε q.D) (P : ℕ → Law)
    (hchain : ∀ i, Reaches K b a ε q.D (P (i+1)) (P i))
    (hlim : Tendsto (fun i => W₂ (P i) (q.μ q.peak)) atTop (𝓝 0))
    (hex : x (q.μ q.peak) < x (P 0)) : q.unstable K b a ε := by
  have hh (n : ℕ) : Reaches K b a ε q.D (P (n+1)) (P 0) := by
    induction n with
    | zero => exact hchain _
    | succ n ih => exact (hchain _).trans hw ih
  have hp := (sub_pos.mpr hex).trans_le (hq.peak_escape (P 0))
  refine ⟨q.distance (P 0),hp,fun r hr => ?_⟩
  obtain ⟨n,hn⟩ := ((hlim.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hr)).exists
  have hl : q.distance (P (n+1)) < r :=
    (q.distance_le _ (Ioo_subset_Icc_self hq.2.1)).trans_lt hn
  have hg := lt_of_not_ge fun he => hp.not_ge (hq.orbit_preserved hw (hh n) he)
  obtain ⟨ν,h₀,hf,t,ht,he⟩ := hh n
  exact ⟨ν,hf,h₀.symm ▸ (show q.distance (P (n+1)) ∈ Ioo 0 r from ⟨hg,hl⟩),
    t,ht,by rw [he]⟩

end Cycle.periodic
end KineticCanards
