module
public import Solution.PairEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Directional calculus for second order observables used in the moment equations. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : E → ℝ}


theorem once {p v : E} {a : ℝ} (hf : ContDiff ℝ 2 f)
    (h : HasDerivAt (fun t : ℝ => f (p+t • v)) a 0) : D₁ f p v = a := by
  have hh : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  simpa using! ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt _ hh).unique h

theorem twice {p v : E} {a : ℝ} (hf : ContDiff ℝ 2 f)
    (h : HasDerivAt (fun t : ℝ => D₁ f (p+t • v) v) a 0) : D₂ f p v = a := by
  have hh : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he := (hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hh
  simpa using! (he.clm_apply (hasDerivAt_const _ v)).unique h

theorem D₁_smul (f : E → ℝ) (p v : E) (a : ℝ) : D₁ f p (a • v) = a*D₁ f p v := by
  rw [D₁,D₁,map_smul,smul_eq_mul]

theorem D₂_smul (f : E → ℝ) (p v : E) (a : ℝ) : D₂ f p (a • v) = a^2*D₂ f p v := by
  simp only [D₂,map_smul,smul_apply,smul_eq_mul,sq,mul_assoc]

namespace Probe
theorem const (a : ℝ) : Probe (fun _ : E => a) := by
  refine ⟨contDiff_const,Moderate.const _,?_,?_⟩
  · simp only [D₁,fderiv_fun_const]
    exact Moderate.const (E := E × E) (0:ℝ)
  simp [D₂]
  exact Moderate.const (E := E × E) (0:ℝ)

variable (hf : Probe f) (hg : Probe g)
include hf hg

theorem mul_one (p v : E) : D₁ (fun p => f p*g p) p v =
    D₁ f p v*g p+f p*D₁ g p v := by
  apply once (hf.smooth.mul hg.smooth)
  simpa using! (hf.along p v 0).mul (hg.along p v 0)

theorem mul_two (p v : E) : D₂ (fun p => f p*g p) p v =
    (D₂ f p v*g p+D₁ f p v*D₁ g p v)+(D₁ f p v*D₁ g p v+f p*D₂ g p v) := by
  apply twice (hf.smooth.mul hg.smooth)
  simp only [hf.mul_one hg]
  simpa using! ((hf.along₂ p v 0).mul (hg.along p v 0)).add ((hf.along p v 0).mul (hg.along₂ p v 0))

theorem mul : Probe (fun p => f p*g p) := by
  have u := Moderate.identity.fst (G := E) |>.comp hf.basic
  have w := Moderate.identity.fst (G := E) |>.comp hg.basic
  refine ⟨hf.smooth.mul hg.smooth,hf.basic.mul hg.basic,?_,?_⟩
  · simp only [hf.mul_one hg]
    exact (hf.first.mul w).add (u.mul hg.first)
  simp only [hf.mul_two hg]
  exact ((hf.second.mul w).add (hf.first.mul hg.first)).add
    ((hf.first.mul hg.first).add (u.mul hg.second))

theorem sub_one (p v : E) : D₁ (fun p => f p-g p) p v = D₁ f p v-D₁ g p v := by
  apply once (hf.smooth.sub hg.smooth)
  simpa using! (hf.along p v 0).sub (hg.along p v 0)

theorem sub_two (p v : E) : D₂ (fun p => f p-g p) p v = D₂ f p v-D₂ g p v := by
  apply twice (hf.smooth.sub hg.smooth)
  simp only [hf.sub_one hg]
  simpa using! (hf.along₂ p v 0).sub (hg.along₂ p v 0)

theorem sub : Probe (fun p => f p-g p) := by
  refine ⟨hf.smooth.sub hg.smooth,hf.basic.sub hg.basic,?_,?_⟩
  · simp only [hf.sub_one hg]; exact hf.first.sub hg.first
  simp only [hf.sub_two hg]; exact hf.second.sub hg.second

omit hg
theorem pow (n : ℕ) : Probe (fun p => f p^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

variable (L : F →L[ℝ] E)

theorem comp_one (p v : F) : D₁ (fun p => f (L p)) p v = D₁ f (L p) (L v) := by
  apply once (hf.smooth.comp L.contDiff)
  simp only [Function.comp_def,map_add,map_smul]
  simpa using! hf.along (L p) (L v) 0

theorem comp_two (p v : F) : D₂ (fun p => f (L p)) p v = D₂ f (L p) (L v) := by
  apply twice (hf.smooth.comp L.contDiff)
  simp only [Function.comp_def,hf.comp_one L,map_add,map_smul]
  simpa using! hf.along₂ (L p) (L v) 0

omit hf in
theorem linear_bound : Moderate L := by
  refine ⟨L.continuous,1,‖L‖,norm_nonneg _,fun p => (L.le_opNorm p).trans ?_⟩
  rw [pow_one]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

theorem comp : Probe (fun p => f (L p)) := by
  have hL := linear_bound L
  have hh := (Moderate.identity (E := F × F))
  refine ⟨hf.smooth.comp L.contDiff,hL.comp hf.basic,?_,?_⟩
  · simp only [hf.comp_one L]; exact hf.lift₁ (hh.fst.comp hL) (hh.snd.comp hL)
  simp only [hf.comp_two L]; exact hf.lift₂ (hh.fst.comp hL) (hh.snd.comp hL)

end Probe
end KineticCanards.Response
