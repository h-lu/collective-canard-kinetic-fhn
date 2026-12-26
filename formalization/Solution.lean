module

public import Statement
public import Solution.FittedConstruction

/-!
# Collective canards in a kinetic FitzHugh–Nagumo population

First construct the common family. Each separate statement follows by
retaining the specified components of the same family.
-/

@[expose] public section
noncomputable section

namespace KineticCanards

/-- Theorems 1.1 and 1.2 and Corollary 1.3 simultaneously, with one common branch. -/
theorem joint (K b Rm : ℝ)
    (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b ∧ b < 1 / 2) (hRm : 1 < Rm ∧ Rm < 2) :
    ∃ A : Family, A.main K b Rm ∧ A.fast K b Rm ∧ A.contrast K b Rm :=
  (Circuit.Fit.construction hK hb hRm).joint hK hb hRm

/-- Theorem 1.1, including the isolated cell, uniform window and orbital instability. -/
theorem theorem_1_1 (K b Rm : ℝ)
    (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b ∧ b < 1 / 2) (hRm : 1 < Rm ∧ Rm < 2) :
    ∃ A : Family, A.main K b Rm := by
  obtain ⟨A,hm,_,_⟩ := joint K b Rm hK hb hRm
  exact ⟨A,hm⟩

/-- Theorem 1.2 on a branch with the full conclusions of Theorem 1.1. -/
theorem theorem_1_2 (K b Rm : ℝ)
    (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b ∧ b < 1 / 2) (hRm : 1 < Rm ∧ Rm < 2) :
    ∃ A : Family, A.main K b Rm ∧ A.fast K b Rm := by
  obtain ⟨A,hm,hf,_⟩ := joint K b Rm hK hb hRm
  exact ⟨A,hm,hf⟩

/-- Corollary 1.3 on a branch with the full conclusions of Theorem 1.1. -/
theorem corollary_1_3 (K b Rm : ℝ)
    (hK : 128 ≤ K) (hb : 1 / 2 - 1 / K < b ∧ b < 1 / 2) (hRm : 1 < Rm ∧ Rm < 2) :
    ∃ A : Family, A.main K b Rm ∧ A.contrast K b Rm := by
  obtain ⟨A,hm,_,hc⟩ := joint K b Rm hK hb hRm
  exact ⟨A,hm,hc⟩

end KineticCanards
