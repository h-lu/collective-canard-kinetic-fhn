module
public import Solution.RiseScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Upper and lower barriers pass through the point of vanishing damping. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L R κ : ℝ}

namespace Rise
variable {Y Z : ℝ → ℝ} (P : Rise L R N κ)

def bottom (L N t : ℝ) := 4*margin L*N*t
def lower (L R N t : ℝ) := 4*margin L-allowance L R N t
def upperWall (L R N t : ℝ) := 4*L^2+allowance L R N t

theorem low_speed (hp : 0 < L) (_ht : 0 ≤ x) (hx : x ≤ 4*margin L) :
    √x ≤ 1/(2*L) := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,hx.trans ?_⟩
  unfold margin
  field_simp
  norm_num

theorem low_force (ht : t ∈ seg) (hx : x ∈ Icc 0 (4*margin L)) :
    32*margin L*N*(1-t)-budget L R N κ t ≤ P.rhs t (√x) := by
  have hp := P.scales.lp
  have hv := low_speed hp hx.1 hx.2
  have hu : 1/(2*L) ≤ 3*L :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [P.scales.large])
  unfold rhs
  linarith [P.fast ht hv,(abs_le.mp (P.forcing t ht _ ⟨sqrt_nonneg _,hv.trans hu⟩)).1]

theorem first_force (ht : t ∈ Icc 0 (1/N)) (hx : x ∈ Icc 0 (4*margin L)) :
    4*margin L*N < P.rhs t (√x) := by
  have hn := P.scales.np
  have hl : t ≤ 1/2 := ht.2.trans (one_div_le_one_div_of_le (by norm_num)
    (by linarith [P.scales.long]))
  have ht' : t ∈ seg := ⟨ht.1,by linarith⟩
  linarith [P.low_force ht' hx,P.scales.atten ht',P.scales.mass,
    mul_le_mul_of_nonneg_left hl P.scales.mass.le]

theorem first_positive : 0 < P.constPart 0 := by
  have hn := P.scales.np
  have hh := P.first_force (t := 0) ⟨le_rfl,by positivity⟩
    (x := 0) ⟨le_rfl,by linarith [P.scales.mg]⟩
  rw [sqrt_zero,← P.lin,mul_zero,add_zero] at hh
  linarith [P.scales.mass]

include P in
theorem floor_bound (ht : t ∈ seg) : margin L*t ≤ lower L R N t := by
  have h₁ : allowance L R N t ≤ margin L := (P.scales.kernel_range ht).2
  unfold lower
  linarith [mul_le_of_le_one_right P.scales.mg.le ht.2,P.scales.mg]

theorem lower_force (ht : t ∈ seg) : -tilt L R N t < P.rhs t (√(lower L R N t)) := by
  have hh : lower L R N t ∈ Icc 0 (4*margin L) :=
    ⟨(mul_nonneg P.scales.mg.le ht.1).trans (P.floor_bound ht),
      sub_le_self _ (P.scales.kernel_range ht).1.le⟩
  linarith [P.low_force ht hh,P.scales.small ht]

include P in
theorem wall_size (ht : t ∈ seg) : upperWall L R N t ∈ Icc ((2*L)^2) ((3*L)^2) := by
  obtain ⟨h₁,h₂⟩ := P.scales.kernel_range ht
  unfold upperWall allowance
  constructor <;> nlinarith [P.scales.large,P.scales.mg_le]

theorem wall_force (ht : t ∈ seg) : P.rhs t (√(upperWall L R N t)) < tilt L R N t := by
  obtain ⟨hl,hu⟩ := P.wall_size ht
  have hh := sqrt_le_sqrt hl
  rw [sqrt_sq (by linarith [P.scales.large] : 0 ≤ 2*L)] at hh
  have hs := sqrt_le_sqrt hu
  rw [sqrt_sq (by linarith [P.scales.large] : 0 ≤ 3*L)] at hs
  unfold rhs
  linarith [P.slow ht hh,(abs_le.mp (P.forcing t ht _ ⟨sqrt_nonneg _,hs⟩)).2,P.scales.small ht]

end Rise
end KineticCanards.Speed
