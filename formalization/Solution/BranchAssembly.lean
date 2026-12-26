module
public import Solution.BranchOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The common constants are fixed before the offset, rate and radii.
Here the ε-indexed models are assembled into the single family. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Branch
variable {K b Rm a ε D E R S c C d M η : ℝ}

def family (K b d c C M L η e : ℝ) (B : ℝ → Model) : Family :=
  ⟨η,e,M,Lower K b c,Upper K b C L,Tilt.geometry K b d,
    fun a ε => (B ε).select K b a ε d⟩

variable {B : ℝ → Model} {L e : ℝ}
namespace Slice
variable (H : Slice K b a ε d Rm c C M L (B ε))
include H

theorem order : (family K b d c C M L η e B).order Rm a ε := by
  let F := (B ε).select K b a ε d
  have he (r : ℝ) (hr : r ∈ band M Rm ε) : (F r).D = (B ε).diff K b a ε d r :=
    (H.shape hr).fixed
  refine ⟨H.osc_strict,?_,?_⟩
  · intro r hr s hs h
    change (F s).D < (F r).D
    rw [he r hr,he s hs]
    exact (H.width hr hs h).strict
  intro r hr s hs h
  change bounds (Lower K b c) (Upper K b C L)
    (((F r).D-(F s).D)/(s^2-r^2)) (ε*(Tilt.inverse K b d a + ε))
  rw [he r hr,he s hs]
  have hw := (H.width hr hs h).scale (H.location hr) H.beta (left_pos H.low) (right_pos H.high)
    H.small.1 (H.in_radius hr).1 h
  have hp := mul_nonneg H.small.1.le (add_nonneg H.star.1 H.small.1.le)
  exact ⟨(mul_le_mul_of_nonneg_right
    (min_le_of_right_le (min_le_right _ _)) hp).trans hw.1,
    hw.2.trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hp)⟩

theorem estimates (hr : R ∈ band M Rm ε) :
    (family K b d c C M L η e B).estimates a ε R := by
  refine ⟨?_,H.diameter hr,H.amplitude hr⟩
  change bounds (Lower K b c) (Upper K b C L)
    (((B ε).select K b a ε d R).D - Tilt.inverse K b d a) ε
  have he : ((B ε).select K b a ε d R).D = (B ε).diff K b a ε d R := (H.shape hr).fixed
  rw [he]
  have hw := (H.location hr).loc
  exact ⟨(mul_le_mul_of_nonneg_right
    (min_le_of_right_le (min_le_left _ _)) H.small.1.le).trans hw.1,
    hw.2.trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left _ _)) H.small.1.le)⟩

theorem branch (ha : a ∈ Icc (a₀ b) (a₀ b + 1/8)) (hm : M*ε^(1/6:ℝ) < Rm) :
    (family K b d c C M L η e B).branch K b Rm a ε := by
  refine ⟨isolated_globalRest H.recovery H.parameter.2 ha H.small.1,hm,H.continuous,H.order,
    fun R hr => ⟨?_,H.periodic hr,H.estimates hr,H.unstable hr⟩⟩
  exact (H.shape hr).fixed.symm ▸ H.posed hr

end Slice

structure Regime (K b d Rm c C M L η e : ℝ) (B : ℝ → Model) : Prop where
  coupling : 128 ≤ K
  parameter : 1/2-1/K < b ∧ b < 1/2
  window : Tilt.Window K b d Rm
  valid : (Tilt.geometry K b d).valid K b Rm η
  offset : η ∈ Ioc (0:ℝ) (1/8)
  rate : 0 < e
  scale : 1 ≤ M
  low : 0 < c
  high : 0 < C
  small : ∀ ε ∈ Ioo 0 e, M*ε^(1/6:ℝ) < Rm
  slice : ∀ a ∈ Icc (a₀ b) (a₀ b+η), ∀ ε ∈ Ioo 0 e, Slice K b a ε d Rm c C M L (B ε)

namespace Regime
variable (H : Regime K b d Rm c C M L η e B)
include H

theorem main : (family K b d c C M L η e B).main K b Rm := by
  refine ⟨H.offset.1,H.rate,H.scale,lower_bound_pos (b_pos H.coupling H.parameter.1)
    (beta_pos H.coupling H.parameter.1) H.low,upper_bound_pos _ _ _ H.high,H.valid,?_⟩
  intro a ha ε he
  exact (H.slice a ha ε he).branch ⟨ha.1,ha.2.trans (add_le_add_right H.offset.2 _)⟩ (H.small ε he)

theorem profile : (family K b d c C M L η e B).profile H.coupling b Rm := by
  intro _ _
  refine ⟨C,H.high,?_⟩
  filter_upwards [Ioo_mem_nhdsGT H.rate] with ε he
  intro a ha R hr _ _ _ _ q hD t ht _
  have h := H.slice a ha ε he
  have hs := h.excursions.rise _ (h.in_slab hr) R (h.in_broad hr) H.coupling
    (h.in_diff hr).1 t ht
  have hq : q.D = (B ε).diff K b a ε d R := (h.shape hr).fixed
  revert hD
  rw [hq]
  exact fun _ => hs

theorem joint :
    ∃ A : Family, A.main K b Rm ∧ A.fast K b Rm ∧ A.contrast K b Rm :=
  ⟨_,H.main.joint_witness H.coupling H.parameter H.window rfl H.profile⟩

end Regime
end KineticCanards.Branch
