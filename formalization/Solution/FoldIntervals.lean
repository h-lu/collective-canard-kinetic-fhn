module
public import Solution.FoldSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Uniform sign estimates along the two sides of the first fold. Compact
slices are taken before selecting a radius. At z = 0 the slope vanishes,
so one uses the curvature there, independently of how small R is.
-/

@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Tilt

def rise (K D z : ℝ) := graph K D (fold K D + z) - height K D
def tangent (K D z : ℝ) := slope K (√D,fold K D + z)
def bend (K D z : ℝ) := curvature K (√D,fold K D + z)

@[simp] theorem rise_at_zero (K D : ℝ) : rise K D 0 = 0 := by simp [rise, height]

theorem rise_cubic {K : ℝ} (hK : 128 ≤ K) (z : ℝ) :
    rise K 0 z = z ^ 2 - z ^ 3 / 3 := by
  rw [rise, fold_zero hK, graph_zero, height_zero hK, f]
  ring

theorem rise_deriv {K : ℝ} (hK : 128 ≤ K) (D z : ℝ) :
    HasDerivAt (rise K D) (tangent K D z) z := by
  have h := (hasDerivAt_id' z).const_add (fold K D)
  simpa only [mul_one] using!
    ((graph_deriv hK D _).comp z h).sub_const (height K D)

theorem tangent_deriv {K : ℝ} (hK : 128 ≤ K) (D z : ℝ) :
    HasDerivAt (tangent K D) (bend K D z) z := by
  have h := (hasDerivAt_id' z).const_add (fold K D)
  simpa only [mul_one] using! (slope_deriv hK (√D) _).comp z h

theorem rise_continuous {K : ℝ} (hK : 128 ≤ K) (D : ℝ) : Continuous (rise K D) :=
  continuous_iff_continuousAt.mpr fun z => (rise_deriv hK D z).continuousAt

theorem tangent_continuous {K : ℝ} (hK : 128 ≤ K) (D : ℝ) : Continuous (tangent K D) :=
  continuous_iff_continuousAt.mpr fun z => (tangent_deriv hK D z).continuousAt

theorem params_zero {K : ℝ} (hK : 128 ≤ K) :
    Tendsto (fun D : ℝ => (√D,fold K D)) (𝓝 0) (𝓝 (0,-1)) := by
  simpa only [Real.sqrt_zero, fold_zero hK] using!
    (continuous_sqrt.tendsto 0).prodMk_nhds (fold_continuousAt hK).tendsto

theorem rise_continuousAt_zero {K : ℝ} (hK : 128 ≤ K) (z : ℝ) :
    ContinuousAt (fun D => rise K D z) 0 := by
  have hf := fold_continuousAt hK
  have hg := (signedGraph_smooth hK).continuous
  unfold rise height graph
  fun_prop

theorem minimum_region {K : ℝ} (hK : 128 ≤ K) :
    ∀ᶠ D in 𝓝 (0 : ℝ),
      fold K D ∈ Jopen ∧ deriv (graph K D) (fold K D) = 0 ∧
        0 < deriv (deriv (graph K D)) (fold K D) ∧
        ∀ v ∈ J, v ≠ fold K D → graph K D (fold K D) < graph K D v := by
  have h : Tendsto sqrt (𝓝 (0 : ℝ)) (𝓝 0) := by simpa using continuous_sqrt.tendsto 0
  filter_upwards [h.eventually (fold_root hK), h.eventually (fold_region hK),
    fold_critical hK] with D hr hc hz
  have hx : fold K D ∈ Jopen := hr.1
  have hx' := Ioo_subset_Icc_self hx
  have hm := slope_increasing hK hc.1
  have hcont : Continuous (graph K D) :=
    continuous_iff_continuousAt.mpr fun x => (graph_deriv hK D x).continuousAt
  refine ⟨hx, by rw [deriv_graph hK]; exact hz, by rw [deriv2_graph hK]; exact hc.1 _ hx', ?_⟩
  intro v hv hne
  rcases lt_or_gt_of_ne hne with hvl | hvr
  · have hdec : StrictAntiOn (graph K D) (Icc v (fold K D)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn
      rw [interior_Icc]
      intro x hxx
      rw [deriv_graph hK]
      exact (hm ⟨hv.1.trans hxx.1.le, hxx.2.le.trans hx.2.le⟩ hx' hxx.2).trans_eq hz
    exact hdec (left_mem_Icc.mpr hvl.le) (right_mem_Icc.mpr hvl.le) hvl
  · have hinc : StrictMonoOn (graph K D) (Icc (fold K D) v) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
      rw [interior_Icc]
      intro x hxx
      rw [deriv_graph hK]
      exact hz.symm.trans_lt (hm hx' ⟨hx.1.le.trans hxx.1.le, hxx.2.le.trans hv.2⟩ hxx.1)
    exact hinc (left_mem_Icc.mpr hvr.le) (right_mem_Icc.mpr hvr.le) hvr

/-- Conditions used to select one common diffusivity interval. -/
structure Shape (K D Rm : ℝ) : Prop where
  critical : tangent K D 0 = 0
  convex : ∀ z ∈ Icc (-1 : ℝ) (1/2), 0 < bend K D z
  positive : ∀ z ∈ Icc (1/2 : ℝ) Rm, 0 < tangent K D z
  upper : ∀ z ∈ Icc (-1 : ℝ) Rm, tangent K D z < 3/2
  gap : rise K D Rm < rise K D (-1)
  comparison : ∀ z ∈ Icc (0 : ℝ) (1/2), bend K D z < 4 * bend K D (-2*z)

theorem shape_region {K Rm : ℝ} (hK : 128 ≤ K) (hRm : 1 < Rm ∧ Rm < 2) :
    ∀ᶠ D in 𝓝 (0 : ℝ), Shape K D Rm := by
  let B := fun p : (ℝ × ℝ) × ℝ => curvature K (p.1.1,p.1.2 + p.2)
  let S := fun p : (ℝ × ℝ) × ℝ => slope K (p.1.1,p.1.2 + p.2)
  have hB : Continuous B := by
    have h := (curvature_smooth hK).continuous
    unfold B
    fun_prop
  have hS : Continuous S := by
    have h := (slope_smooth hK).continuous
    unfold S
    fun_prop
  have hc := uniform_lt (p := (0,-1)) (s := Icc (-1 : ℝ) (1/2)) isCompact_Icc
    (F := fun _ => 0) continuous_const hB (fun z hz => by
      dsimp [B]; rw [curvature_zero hK]; linarith [hz.2])
  have hp := uniform_lt (p := (0,-1)) (s := Icc (1/2 : ℝ) Rm) isCompact_Icc
    (F := fun _ => 0) continuous_const hS (fun z hz => by
      dsimp [S]; rw [slope_zero hK]
      nlinarith [mul_pos (show 0 < z by linarith [hz.1]) (show 0 < 2-z by linarith [hz.2, hRm.2])])
  have hu := uniform_lt (p := (0,-1)) (s := Icc (-1 : ℝ) Rm) isCompact_Icc hS
    (G := fun _ => 3/2) continuous_const (fun z _ => by
      dsimp [S]; rw [slope_zero hK]; linarith [sq_nonneg (-1 + z)])
  have hcmp := uniform_lt (p := (0,-1)) (s := Icc (0 : ℝ) (1/2)) isCompact_Icc hB
    (G := fun p => 4 * B (p.1,-2*p.2)) (by fun_prop) (fun z hz => by
      dsimp [B]; rw [curvature_zero hK, curvature_zero hK]; linarith [hz.1])
  have hg : rise K 0 Rm < rise K 0 (-1) := by
    rw [rise_cubic hK, rise_cubic hK]
    have h : 0 < Rm + 1 := by linarith [hRm.1]
    linarith [mul_pos (sq_pos_of_pos (sub_pos.mpr hRm.2)) h]
  have hgap := (rise_continuousAt_zero hK Rm).eventually_lt
    (rise_continuousAt_zero hK (-1)) hg
  have ht := params_zero hK
  filter_upwards [fold_critical hK, ht.eventually hc, ht.eventually hp, ht.eventually hu,
    hgap, ht.eventually hcmp] with D h₀ h₁ h₂ h₃ h₄ h₅
  exact ⟨by simpa [tangent] using h₀, h₁, h₂, h₃, h₄, h₅⟩

end KineticCanards.Tilt
