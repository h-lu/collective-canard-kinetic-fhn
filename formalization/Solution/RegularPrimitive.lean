module
public import Solution.KernelRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Primitive in the voltage coordinate preserves polynomial bounds on every derivative. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

theorem partial_interval (h : Regular F) (p v : Base) (a b : ℝ) :
    HasDerivAt (fun r => ∫ t in Ioc a b, F (line p v r,t))
      (∫ t in Ioc a b, paramDir v F (p,t)) 0 := by
  have hd := (h.dir (v,0)).smooth.continuous
  have hc : Continuous (line p v) := continuous_iff_continuousAt.mpr
    fun r => (line_deriv p v r).continuousAt
  obtain ⟨C,hC⟩ := (((isCompact_Icc (a := -1) (b := 1)).image hc).prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn hd.continuousOn
  have hi := (h.smooth.continuous.comp
    (continuous_const (y := line p v 0) |>.prodMk (continuous_id (X := ℝ))))
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r t => F (line p v r,t)) (μ := volume.restrict (Ioc a b))
    (F' := fun r t => paramDir v F (line p v r,t))
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun r => (h.smooth.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht r hr =>
      hC _ ⟨mem_image_of_mem _ hr,Ioc_subset_Icc_self ht⟩)
    (integrableOn_const (C := C) measure_Ioc_lt_top.ne)
    (ae_of_all _ fun t r _ => param_deriv h (line_deriv p v r) t)
  simpa only [line_zero] using he.2

theorem prim_dir (h : Regular F) (v : Point) :
    δ v (prim F) = fun y => prim (paramDir v.1 F) y + v.2*F y := by
  have hs := prim_smooth h.smooth
  ext ⟨p,u⟩
  have hp : HasDerivAt (fun r => prim F (line p v.1 r,u)) (prim (paramDir v.1 F) (p,u)) 0 :=
    (partial_interval h p v.1 0 u).sub (partial_interval h p v.1 u 0)
  have he : HasDerivAt (fun r => prim F (line p v.1 r,u))
      (paramDir v.1 (prim F) (line p v.1 0,u)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun r => (line p v.1 r,u)) 0
      (hs.differentiable (by simp) _).hasFDerivAt
      ((line_deriv p v.1 0).prodMk (hasDerivAt_const _ _))
  have hu : HasDerivAt (fun t => prim F (p,t)) (voltage (prim F) (p,u)) u :=
    (hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  rw [line_zero] at he
  rw [dir_eq hs,he.unique hp,hu.unique (prim_deriv h.smooth p u)]

theorem prim_growth (h : Growth F) : Growth (prim F) := by
  intro s hs
  obtain ⟨n,C,hC,hh⟩ := h s hs
  refine ⟨n+1,C,hC,fun p hp u => ?_⟩
  have hl : ∀ t ∈ uIoc (0:ℝ) u, ‖F (p,t)‖ ≤ C*(1+|u|)^n := by
    intro t ht
    have hx : |t| ≤ |u| := by
      apply abs_le.mpr
      exact uIcc_subset_Icc (a₁ := (0:ℝ)) ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
        ⟨neg_abs_le _,le_abs_self _⟩ (uIoc_subset_uIcc ht)
    exact (hh p hp t).trans (by gcongr)
  rw [prim,← Real.norm_eq_abs,pow_succ,← mul_assoc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hl).trans ?_
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem prim_regular (h : Regular F) : Regular (prim F) := by
  refine ⟨prim_smooth h.smooth,fun n => ?_⟩
  induction n generalizing F with
  | zero => exact prim_growth h.growth
  | succ n ih =>
    refine ⟨prim_growth h.growth,fun v => ?_⟩
    rw [prim_dir h]
    exact (ih (h.dir (v.1,0))).add (((constant v.2).mul h).control n)
      (prim_smooth (h.dir _).smooth) (contDiff_const.mul h.smooth)

end KineticCanards.Poisson
