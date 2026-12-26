module
public import Solution.BranchThreshold

/-! Reduction to fitting the history at prescribed diffusivity. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Branch
variable {K b Rm a ε D E R S c C d M η : ℝ}

def Construction (K b Rm : ℝ) : Prop :=
  ∀ δ > 0, ∃ d ∈ Ioc (0:ℝ) δ, ∃ c > 0, ∃ C > 0,
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ B, Excursions K b d Rm ε c C B

theorem Construction.joint (h : Construction K b Rm)
    (hK : 128 ≤ K) (hb : 1/2-1/K < b ∧ b < 1/2) (hR : 1 < Rm ∧ Rm < 2) :
    ∃ A : Family, A.main K b Rm ∧ A.fast K b Rm ∧ A.contrast K b Rm := by
  obtain ⟨D,hw⟩ := Tilt.window_exists hK hb.1 hR
  obtain ⟨δ,hδ,hreg⟩ := regular_small hK hb.1 hw
  obtain ⟨d,hd,c,hc,C,hC,hfit⟩ := h δ hδ.1
  obtain ⟨M,L,η,e,B,hB⟩ := regime hK hb hR (hw.restrict ⟨hd.1,hd.2.trans hδ.2⟩)
    (hreg d hd) hc hC hfit
  exact hB.joint

end KineticCanards.Branch
