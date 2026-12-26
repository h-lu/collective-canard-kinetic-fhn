module
public import Solution.VoltageCorrection
public import Solution.LocalDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The left fold and the local minimizing property on the precise interval
used in the comparison types. The endpoints are kept fixed in D.
-/

@[expose] public section
noncomputable section

open Set Filter Real
open scoped Topology ContDiff

namespace KineticCanards

theorem f_deriv (x : ℝ) : HasDerivAt f (1 - x ^ 2) x := by
  convert! (hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 3) using 1
  ring

namespace Tilt
open EvenDescent

abbrev J := Icc (-3 / 2 : ℝ) (-1 / 2)
abbrev Jopen := Ioo (-3 / 2 : ℝ) (-1 / 2)

def slope (K : ℝ) := right (signedGraph K)
def curvature (K : ℝ) := right (slope K)

theorem slope_smooth {K : ℝ} (hK : 128 ≤ K) : ContDiff ℝ ∞ (slope K) :=
  right_smooth (signedGraph_smooth hK)

theorem curvature_smooth {K : ℝ} (hK : 128 ≤ K) : ContDiff ℝ ∞ (curvature K) :=
  right_smooth (slope_smooth hK)

theorem graph_deriv {K : ℝ} (hK : 128 ≤ K) (D x : ℝ) :
    HasDerivAt (graph K D) (slope K (√D,x)) x :=
  right_deriv (signedGraph_smooth hK) _ _

theorem slope_deriv {K : ℝ} (hK : 128 ≤ K) (σ x : ℝ) :
    HasDerivAt (fun v => slope K (σ,v)) (curvature K (σ,x)) x :=
  right_deriv (slope_smooth hK) _ _

theorem deriv_graph {K : ℝ} (hK : 128 ≤ K) (D : ℝ) :
    deriv (graph K D) = fun v => slope K (√D,v) :=
  funext fun x => (graph_deriv hK D x).deriv

theorem deriv2_graph {K : ℝ} (hK : 128 ≤ K) (D x : ℝ) :
    deriv (deriv (graph K D)) x = curvature K (√D,x) := by
  rw [deriv_graph hK]
  exact (slope_deriv hK _ _).deriv

theorem slope_eq {K : ℝ} (hK : 128 ≤ K) (σ x : ℝ) :
    slope K (σ,x) = 1 - x ^ 2 + σ ^ 2 * right (correction K) (σ,x) := by
  have hd := right_deriv (signedGraph_smooth hK) σ x
  simp_rw [signedGraph_eq hK] at hd
  exact hd.unique ((f_deriv x).add ((right_deriv (correction_smooth hK) σ x).const_mul (σ ^ 2)))

theorem slope_zero {K : ℝ} (hK : 128 ≤ K) (x : ℝ) :
    slope K (0,x) = 1 - x ^ 2 := by simp [slope_eq hK]

theorem curvature_zero {K : ℝ} (hK : 128 ≤ K) (x : ℝ) :
    curvature K (0,x) = -2 * x := by
  have hd := slope_deriv hK 0 x
  simp_rw [slope_zero hK] at hd
  have h := hd.unique (((hasDerivAt_id' x).pow 2).const_sub 1)
  simpa using h

theorem fold_region {K : ℝ} (hK : 128 ≤ K) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), (∀ x ∈ J, 0 < curvature K (σ,x)) ∧
      slope K (σ,-3/2) < 0 ∧ 0 < slope K (σ,-1/2) := by
  have hc := uniform_lt (s := J) (p := (0 : ℝ)) isCompact_Icc
    (F := fun _ => 0) continuous_const (curvature_smooth hK).continuous
    (fun x hx => by rw [curvature_zero hK]; linarith [hx.2])
  have h (x : ℝ) : Continuous (fun σ => slope K (σ,x)) :=
    (slope_smooth hK).continuous.comp (continuous_id.prodMk continuous_const)
  have hl := ((h (-3/2)).tendsto 0).eventually (gt_mem_nhds
    (show slope K (0, -3/2) < 0 by rw [slope_zero hK]; norm_num))
  have hr := ((h (-1/2)).tendsto 0).eventually (lt_mem_nhds
    (show 0 < slope K (0, -1/2) by rw [slope_zero hK]; norm_num))
  exact hc.and (hl.and hr)

theorem slope_increasing {K σ : ℝ} (hK : 128 ≤ K)
    (h : ∀ x ∈ J, 0 < curvature K (σ,x)) :
    StrictMonoOn (fun x => slope K (σ,x)) J := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (slope_deriv hK σ x).continuousAt.continuousWithinAt)
  intro x hx
  rw [(slope_deriv hK σ x).deriv]
  exact h x (interior_subset hx)

open scoped Classical in
def signedFold (K σ : ℝ) :=
  if h : ∃ x ∈ Jopen, slope K (σ,x) = 0 then h.choose else -1

theorem fold_root {K : ℝ} (hK : 128 ≤ K) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), signedFold K σ ∈ Jopen ∧
      (∀ x ∈ J, slope K (σ,x) = 0 ↔ x = signedFold K σ) := by
  filter_upwards [fold_region hK] with σ hs
  obtain ⟨hc, hl, hr⟩ := hs
  have ex : ∃ x ∈ Jopen, slope K (σ,x) = 0 := by
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc (f := fun x => slope K (σ,x))
      (a := -3/2) (b := -1/2) (by norm_num)
      (fun y _ => (slope_deriv hK σ y).continuousAt.continuousWithinAt)
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hl.le, hr.le⟩)
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, he⟩
    · rintro rfl
      exact hl.ne he
    · rintro rfl
      exact hr.ne' he
  have hsf : signedFold K σ ∈ Jopen ∧ slope K (σ,signedFold K σ) = 0 := by
    rw [signedFold, dite_eq_left ex]
    exact ex.choose_spec
  refine ⟨hsf.1, fun x hx => ⟨?_, ?_⟩⟩
  · intro e
    exact (slope_increasing hK hc).injOn hx (Ioo_subset_Icc_self hsf.1) (e.trans hsf.2.symm)
  · rintro rfl
    exact hsf.2

theorem signedFold_zero {K : ℝ} (hK : 128 ≤ K) : signedFold K 0 = -1 := by
  symm
  exact ((fold_root hK).self_of_nhds.2 _ (by norm_num [J])).mp
    (by rw [slope_zero hK]; norm_num)

theorem fold_germ {K : ℝ} (hK : 128 ≤ K) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ (signedFold K) σ ∧
      signedFold K (-σ) = signedFold K σ := by
  have hr := fold_root hK
  have hn : Tendsto Neg.neg (𝓝 (0 : ℝ)) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : ℝ)
  filter_upwards [hr, eventually_eventually_nhds.mpr hr, hn.eventually hr, fold_region hK]
    with σ hs hv he hreg
  have hd := hreg.1 _ (Ioo_subset_Icc_self hs.1)
  constructor
  · exact ScalarImplicit.root_smooth (F := slope K)
      (slope_smooth hK).contDiffAt (slope_deriv hK _ _) hd.ne'
      (Icc_mem_nhds hs.1.1 hs.1.2) (hv.mono (fun _ h => h.2))
  · symm
    apply (he.2 _ (Ioo_subset_Icc_self hs.1)).mp
    rw [show slope K (-σ,signedFold K σ) = slope K (σ,signedFold K σ) from
      right_even (signedGraph_smooth hK) (signedGraph_even hK) σ _]
    exact (hs.2 _ (Ioo_subset_Icc_self hs.1)).mpr rfl

def fold (K D : ℝ) := signedFold K (√D)

theorem fold_zero {K : ℝ} (hK : 128 ≤ K) : fold K 0 = -1 := by
  simp [fold, signedFold_zero hK]

theorem fold_smooth {K : ℝ} (hK : 128 ≤ K) :
    ∃ a : ℝ, 0 < a ∧ ContDiffOn ℝ ∞ (fold K) (Icc 0 a) :=
  local_lift (fold_germ hK)

theorem fold_continuousAt {K : ℝ} (hK : 128 ≤ K) : ContinuousAt (fold K) 0 := by
  have hs := (fold_germ hK).self_of_nhds.1.continuousAt
  exact (show ContinuousAt (signedFold K) (√0) by simpa).comp continuous_sqrt.continuousAt

end Tilt
end KineticCanards
