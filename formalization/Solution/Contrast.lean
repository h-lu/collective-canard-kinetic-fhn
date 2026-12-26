module

public import Solution.Rest

/-!
The implication from the full branch to Corollary 1.3. Restricting the
offset range preserves the cycle function itself, all radius estimates
and the common entry and exit times for Theorem 1.2.
-/

@[expose] public section
noncomputable section
open Set

namespace KineticCanards
namespace Family

def trim (A : Family) : Family := { A with η := min A.η (1 / 8) }

theorem trim_main {K b Rm : ℝ} {A : Family} (h : A.main K b Rm) :
    A.trim.main K b Rm := by
  obtain ⟨hη, he, hm, hc, hC, hg, hbranch⟩ := h
  have hsub : Icc (a₀ b) (a₀ b + A.trim.η) ⊆ Icc (a₀ b) (a₀ b + A.η) :=
    Icc_subset_Icc_right (add_le_add_right (min_le_left A.η (1 / 8)) (a₀ b))
  refine ⟨lt_min hη (by norm_num), he, hm, hc, hC, ?_, fun a ha => hbranch a (hsub ha)⟩
  obtain ⟨hD, hxf, hs, hΦ, hmc, hd, hx, hl, haf, hp, hinv⟩ := hg
  exact ⟨hD, hxf, hs, hΦ, hmc, hd, hx, hl, haf, hp, fun a ha => hinv a (hsub ha)⟩

theorem trim_fast {K b Rm : ℝ} {A : Family} (h : A.fast K b Rm) :
    A.trim.fast K b Rm := by
  intro d hd
  obtain ⟨C, hC, e, he, H⟩ := h d hd
  exact ⟨C, hC, e, he, fun a ha =>
    H a ⟨ha.1, ha.2.trans (add_le_add_right (min_le_left _ _) _)⟩⟩

theorem contrast_on_trim {K b Rm : ℝ} {A : Family} (hK : 128 ≤ K)
    (hb : 1 / 2 - 1 / K < b ∧ b < 1 / 2) (h : A.main K b Rm) :
    A.trim.contrast K b Rm := by
  intro a ha ε hε R hR
  have ha₁ : a ∈ Icc (a₀ b) (a₀ b + 1 / 8) :=
    ⟨ha.1, ha.2.trans (add_le_add_right (min_le_right _ _) _)⟩
  obtain ⟨_, _, _, _, _, hg, hbranch⟩ := trim_main h
  obtain ⟨_, _, _, _, hcycle⟩ := hbranch a ha ε hε
  have hd := (hcycle R hR).2.1.1
  exact averaged_globalRest hK hb ha₁ hε.1 ⟨hd.1.le, hd.2.trans hg.1.2.le⟩

end Family

/-- Exact reduction, including the common witness. No kinetic branch
existence is inferred from planar rest. -/
theorem joint_iff_fast : Claims.joint ↔ Claims.theorem_1_2 := by
  constructor
  · intro h K b Rm hK hb hRm
    obtain ⟨A, hm, hf, _⟩ := h K b Rm hK hb hRm
    exact ⟨A, hm, hf⟩
  · intro h K b Rm hK hb hRm
    obtain ⟨A, hm, hf⟩ := h K b Rm hK hb hRm
    exact ⟨A.trim, Family.trim_main hm, Family.trim_fast hf, Family.contrast_on_trim hK hb hm⟩

theorem contrast_iff_main : Claims.corollary_1_3 ↔ Claims.theorem_1_1 := by
  constructor
  · intro h K b Rm hK hb hRm
    obtain ⟨A, hm, _⟩ := h K b Rm hK hb hRm
    exact ⟨A, hm⟩
  · intro h K b Rm hK hb hRm
    obtain ⟨A, hm⟩ := h K b Rm hK hb hRm
    exact ⟨A.trim, Family.trim_main hm, Family.contrast_on_trim hK hb hm⟩

end KineticCanards
