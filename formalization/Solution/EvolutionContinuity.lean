module
public import Solution.Realization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strong mean square continuity by separating the finite variation part
from the Gaussian increment. The initial data need only have second moments. -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology
namespace KineticCanards.Driven
open Wiener

variable {K b ε D : ℝ} (h : Range K b ε) (a : ℝ) (hD : 0 ≤ D)
    (m : Signal) (q : Law) {s t : ℝ}

include hD

theorem kick_rms (hs : 0 ≤ s) (ht : 0 ≤ t) :
    rms (product q) (kick D s - kick D t) = √(2*D*|s-t|) := by
  let _ := q.property.1
  have he := (kick_mem hD q hs).sub (kick_mem hD q ht)
  rw [rms_integral he.aestronglyMeasurable,← inc_square hD ht hs]
  have hm : Measurable (fun ω => increment D t s ω ^2) := (measurable_inc D t s).pow_const _
  have hp : MeasurePreserving Prod.snd (product q) P := measurePreserving_snd
  have hh := integral_map hp.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq] at hh
  rw [hh]
  simp only [Pi.sub_apply,kick,point_sub,point_norm_sq,sub_self,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero,increment]

theorem core_rms_continuous (ht : 0 ≤ t) :
    Tendsto (fun s => rms (product q) (core h a D m s - core h a D m t))
      (𝓝[Ici (0:ℝ)] t) (𝓝 0) := by
  let T := t+1
  let X := core h a D m
  let F := fun s (z : Space) => ‖X s z - X t z‖^2
  let B := fun z : Space => 4 * envelope K b a ε m (noise D z.2) T z.1
  have hmem : ∀ᶠ s in 𝓝[Ici (0:ℝ)] t, s ∈ Icc 0 T :=
    inter_mem_nhdsWithin _ (Iic_mem_nhds (by unfold T; linarith))
  have hm : ∀ᶠ s in 𝓝[Ici (0:ℝ)] t, AEStronglyMeasurable (F s) (product q) := by
    filter_upwards [hmem] with s hs
    exact (((core_mem h a hD m q hs.1).sub (core_mem h a hD m q ht)).aestronglyMeasurable.norm.pow 2)
  have hb : ∀ᶠ s in 𝓝[Ici (0:ℝ)] t, ∀ᵐ z ∂(product q), ‖F s z‖ ≤ B z := by
    filter_upwards [hmem] with s hs
    refine ae_of_all _ fun z => ?_
    have h₁ : ‖X s z‖^2 ≤ envelope K b a ε m (noise D z.2) T z.1 :=
      envelope_bound h a m _ _ hs
    have h₂ : ‖X t z‖^2 ≤ envelope K b a ε m (noise D z.2) T z.1 :=
      envelope_bound h a m _ _ ⟨ht,by unfold T; linarith⟩
    unfold F B
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (X s z) (X t z)) 2
    nlinarith [sq_nonneg (‖X s z‖ - ‖X t z‖)]
  have hl : ∀ᵐ z ∂(product q), Tendsto (fun s => F s z) (𝓝[Ici (0:ℝ)] t) (𝓝 0) := by
    refine ae_of_all _ fun z => ?_
    have hc : Continuous (fun s => X s z) := path_continuous _ _ _ _ _
    have H := ((hc.tendsto t).sub_const (X t z)).norm.pow 2
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at H
    exact H.mono_left nhdsWithin_le_nhds
  have hi := tendsto_integral_filter_of_dominated_convergence
    (f := fun _ => 0) B hm hb ((envelope_int a hD m q K b ε T).const_mul 4) hl
  rw [integral_zero] at hi
  have hsq := hi.sqrt
  rw [sqrt_zero] at hsq
  apply hsq.congr'
  filter_upwards [hmem] with s hs
  exact (rms_integral ((core_mem h a hD m q hs.1).sub
    (core_mem h a hD m q ht)).aestronglyMeasurable).symm

theorem random_rms_continuous (ht : 0 ≤ t) :
    Tendsto (fun s => rms (product q) (random h a D m s - random h a D m t))
      (𝓝[Ici (0:ℝ)] t) (𝓝 0) := by
  have hh : Continuous (fun s => √(2*D*|s-t|)) := by fun_prop
  have hl := hh.continuousWithinAt (s := Ici (0:ℝ)) (x := t) |>.tendsto
  simp only [sub_self,abs_zero,mul_zero,sqrt_zero] at hl
  have he := (core_rms_continuous h a hD m q ht).add hl
  rw [add_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => rms_nonneg _ _)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [random_eq,random_eq,add_sub_add_comm,← kick_rms hD q hs ht]
  exact rms_add ((core_mem h a hD m q hs).sub (core_mem h a hD m q ht))
    ((kick_mem hD q hs).sub (kick_mem hD q ht))

theorem evolution_continuous : lawContinuous (Ici 0) (evolution h a hD m q) := by
  apply lawContinuous_iff.mpr
  intro t ht
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (random_rms_continuous h a hD m q ht) (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply,← w₂_dist]
  exact w₂_map_rms_le (random_mem h a hD m q hs) (random_mem h a hD m q ht)
    (evolution_map h a hD m q hs).map_eq.symm (evolution_map h a hD m q ht).map_eq.symm

end KineticCanards.Driven
