module
public import Solution.DriveSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Contraction, pointwise iteration from zero, and choice independent of the norm. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Circuit
open Variance Speed Passage Passage.Stage Response
open EvenDescent (right right_smooth right_deriv)


variable {K b Rm L A ρ s t : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable {R r h d e : ℝ} {j : Stage} {n : ℕ} {J I : Drive}


structure Shrinks (L R r h : ℝ) (F : Drive → Drive) : Prop where
  weight : Gauge L R r
  nn : 0 ≤ h
  maps : ∀ J, Ball L R r h J → Ball L R r h (F J)
  halves : ∀ J I d, Ball L R r h J → Ball L R r h I → Apart L R r d J I →
    Apart L R r (d/2) (F J) (F I)

def canonical (F : Drive → Drive) : Drive :=
  fun n j t => limUnder atTop fun k => F^[k] 0 n j t

namespace Drive
local instance : TopologicalSpace Stage := ⊥
local instance : DiscreteTopology Stage := ⟨rfl⟩

theorem unpack_apart (G : Gauge L R r) (f g : Space h) :
    Apart L R r (dist f g) (unpack L R r f) (unpack L R r g) := by
  intro n j t ht
  rw [unpack_eq _ _ _ ht,unpack_eq _ _ _ ht,← sub_mul,abs_mul,abs_of_pos (G.pos j ht),← Real.dist_eq]
  exact mul_le_mul_of_nonneg_right (BoundedContinuousFunction.dist_coe_le_dist
    (f := f) (g := g) (n,j,⟨t,ht⟩)) (G.pos j ht).le

theorem pack_le (G : Gauge L R r) (hJ : Ball L R r h J) (hI : Ball L R r h I)
    (hu : Apart L R r d J I) : dist (pack G hJ) (pack G hI) ≤ d := by
  apply (BoundedContinuousFunction.dist_le (hu.nonneg G)).mpr
  rintro ⟨n,j,t,ht⟩
  change dist (J n j t/gauge L R r j t) (I n j t/gauge L R r j t) ≤ d
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos (G.pos j ht),div_le_iff₀ (G.pos j ht)]
  exact hu n j t ht

end Drive

namespace Shrinks
variable {F : Drive → Drive} (H : Shrinks L R r h F)
include H

theorem exists_fixed : ∃ J, Ball L R r h J ∧ F J = J := by
  let G := H.weight
  let T := fun f : Drive.Space h => Drive.pack G (H.maps _ (Drive.unpack_ball G f))
  have hc : ContractingWith (1/2) T := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    have hh := H.halves _ _ _ (Drive.unpack_ball G f) (Drive.unpack_ball G g) (Drive.unpack_apart G f g)
    refine (Drive.pack_le G (H.maps _ (Drive.unpack_ball G f)) (H.maps _ (Drive.unpack_ball G g))
      hh).trans ?_
    norm_num; linarith
  obtain ⟨f,hf,_⟩ := hc.exists_fixedPoint (Drive.pack G (Ball.zero G H.nn)) (edist_ne_top _ _)
  refine ⟨_,Drive.unpack_ball G f,?_⟩
  exact (Drive.unpack_pack G (H.maps _ (Drive.unpack_ball G f))).symm.trans (congrArg (Drive.unpack L R r) hf)

theorem identify (hJ : Ball L R r h J) (hf : F J = J) : canonical F = J := by
  have he (k : ℕ) : Ball L R r h (F^[k] 0) ∧
      Apart L R r ((1/2:ℝ)^k*(2*h)) (F^[k] 0) J := by
    induction k with
    | zero =>
      have hh := Ball.zero H.weight H.nn
      exact ⟨hh,by simpa using hh.near hJ⟩
    | succ k ih =>
      have hh := H.halves _ _ _ ih.1 hJ ih.2
      rw [hf] at hh
      rw [Function.iterate_succ_apply',show (1/2:ℝ)^(k+1)*(2*h) = (1/2:ℝ)^k*(2*h)/2 by ring]
      exact ⟨H.maps _ ih.1,hh⟩
  funext n j t
  apply Tendsto.limUnder_eq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  by_cases ht : t ∈ seg
  · have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (2*h)).mul_const (gauge L R r j t)
    simp only [zero_mul] at hl
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (he k).2 n j t ht) hl
  simpa only [hJ.off n j t ht,fun k => (he k).1.off n j t ht,sub_zero,norm_zero] using!
    (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))

theorem fixed : Ball L R r h (canonical F) ∧ F (canonical F) = canonical F := by
  obtain ⟨J,hj,hf⟩ := H.exists_fixed
  rw [H.identify hj hf]
  exact ⟨hj,hf⟩

end Shrinks
end KineticCanards.Circuit
