module
public import Solution.HistorySlope
import Mathlib.Tactic.Linarith

/-! Local two-sided estimates on a connected interval telescope
without any minimum separation of the endpoints. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace KineticCanards

theorem chain_interval {a b : ℝ} (hab : a ≤ b) (P : ℝ → ℝ → Prop)
    (htrans : ∀ x y z, P x y → P y z → P x z)
    (hloc : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, y ∈ Icc a b →
      (x ≤ y → P x y) ∧ (y ≤ x → P y x)) : P a b := by
  let s := {x | x ∈ Icc a b ∧ P a x}
  have ha := left_mem_Icc.mpr hab
  have hs : a ∈ s := ⟨ha,((hloc a ha).self_of_nhds ha).1 le_rfl⟩
  have hn : s.Nonempty := ⟨a,hs⟩
  have hb : b ∈ upperBounds s := fun _ hx => hx.1.2
  have hx := isLUB_csSup hn ⟨b,hb⟩
  have hi : sSup s ∈ Icc a b := ⟨hx.1 hs,hx.2 hb⟩
  obtain ⟨u,hu,he⟩ := (mem_closure_iff_frequently.mp (hx.mem_closure hn)).and_eventually
    (hloc _ hi) |>.exists
  have hp := htrans a u (sSup s) hu.2 ((he hu.1).2 (hx.1 hu))
  rcases hi.2.eq_or_lt with h|h
  · rwa [h] at hp
  have hq : ∀ᶠ v in 𝓝[>] (sSup s), v ∈ s := by
    filter_upwards [(hloc _ hi).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      (gt_mem_nhds h).filter_mono nhdsWithin_le_nhds] with v hv hv' hh
    have hh' : sSup s < v := hv'
    have hm : v ∈ Icc a b := ⟨hi.1.trans hh'.le,hh.le⟩
    exact ⟨hm,htrans _ _ _ hp ((hv hm).1 hh'.le)⟩
  obtain ⟨v,hv,hgt⟩ := (hq.and self_mem_nhdsWithin).exists
  exact False.elim ((not_lt_of_ge (hx.1 hv)) hgt)

def Descends (f : ℝ → ℝ) (c C D x y : ℝ) :=
  bounds c C (f x - f y) (D*(y^2-x^2))

namespace Descends
variable {f : ℝ → ℝ} {c C D x y z : ℝ}

theorem refl : Descends f c C D x x := by simp [Descends,bounds]

theorem trans (h : Descends f c C D x y) (g : Descends f c C D y z) :
    Descends f c C D x z :=
  ⟨by linarith [h.1,g.1],by linarith [h.2,g.2]⟩

theorem global {J : Set ℝ} (hJ : OrdConnected J)
    (hloc : ∀ r ∈ J, ∀ᶠ s in 𝓝 r, s ∈ J →
      (r ≤ s → Descends f c C D r s) ∧ (s ≤ r → Descends f c C D s r))
    (hx : x ∈ J) (hy : y ∈ J) (hle : x ≤ y) : Descends f c C D x y := by
  apply chain_interval hle (Descends f c C D) (fun _ _ _ => trans)
  intro r hr
  have hs := hJ.out hx hy
  exact (hloc r (hs hr)).mono fun s h hm => h (hs hm)

end Descends
end KineticCanards
