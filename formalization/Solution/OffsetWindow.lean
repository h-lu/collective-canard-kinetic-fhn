module
public import Solution.WindowLanding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Preparing the scalar implicit equation for the diffusivity. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Branch
variable {K b Rm a ε D E R S c C d M η : ℝ}

def Slope (f : ℝ → ℝ) (J : Set ℝ) (l u : ℝ) :=
  ∀ x ∈ J, ∀ y ∈ J, x < y → bounds l u (f y - f x) (y-x)

theorem Slope.mono {f : ℝ → ℝ} {J : Set ℝ} {l u : ℝ} (hs : Slope f J l u)
    (hl : 0 < l) : StrictMonoOn f J := fun x hx y hy h =>
  sub_pos.mp ((mul_pos hl (sub_pos.mpr h)).trans_le (hs x hx y hy h).1)

theorem Slope.cont {f : ℝ → ℝ} {J : Set ℝ} {l u : ℝ} (hs : Slope f J l u)
    (hl : 0 < l) (hu : 0 < u) : ContinuousOn f J := by
  apply LipschitzOnWith.continuousOn (K := (⟨u,hu.le⟩ : NNReal))
  refine LipschitzOnWith.of_dist_le_mul ?_
  have hi (x) (hx : x ∈ J) (y) (hy : y ∈ J) (h : x < y) :
      dist (f y) (f x) ≤ u*dist y x := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr h),
      abs_of_pos (sub_pos.mpr (hs.mono hl hx hy h))]
    exact (hs x hx y hy h).2
  intro x hx y hy
  rcases lt_trichotomy x y with h|h|h
  · rw [dist_comm,dist_comm x]
    exact hi x hx y hy h
  · simp [h]
  exact hi y hy x hx h

def regular (K b d : ℝ) :=
  Slope (Tilt.offset K b) (Icc 0 d) (β K b/2) (2*β K b)

theorem regular_small (hK : 128 ≤ K) (hb : 1/2 - 1/K < b)
    (hw : Tilt.Window K b d Rm) :
    ∃ e ∈ Ioc (0:ℝ) d, ∀ t ∈ Ioc (0:ℝ) e, regular K b t := by
  have hd := hw.domain.1
  have hp := beta_pos hK hb
  let f := Tilt.offset K b
  let g := derivWithin f (Icc 0 d)
  have hs := Tilt.offset_smooth hK b hw.smooth
  have hc : ContinuousOn g (Icc 0 d) := hs.continuousOn_derivWithin (uniqueDiffOn_Icc hd) (by simp)
  have h0 := left_mem_Icc.mpr hd.le
  have he : g 0 = β K b :=
    ((Tilt.offset_deriv hK b).mono Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc hd 0 h0)
  have h₁ : g 0 ∈ Ioo (β K b/2) (2*β K b) := by rw [he]; exact ⟨by linarith,by linarith⟩
  have hi := (hc _ h0).eventually (isOpen_Ioo.mem_nhds h₁)
  rw [nhdsWithin_Icc_eq_nhdsGE hd] at hi
  obtain ⟨e,he',he''⟩ := closed_neighborhood (Eventually.and (Icc_mem_nhdsGE hd) hi)
  have hed := (he'' e (right_mem_Icc.mpr he'.le)).1.2
  refine ⟨e,⟨he',hed⟩,fun t ht x hx y hy hxy => ?_⟩
  have hu := Icc_subset_Icc hx.1 (hy.2.trans ht.2)
  have hv : Icc x y ⊆ Icc (0:ℝ) d := hu.trans (Icc_subset_Icc_right hed)
  have hh (z : ℝ) (hz : z ∈ Ioo x y) : HasDerivAt f (g z) z := by
    have hm : Icc (0:ℝ) d ∈ 𝓝 z := mem_of_superset (Icc_mem_nhds hz.1 hz.2) hv
    exact ((hs.differentiableOn (by simp) z (mem_of_mem_nhds hm)).hasDerivWithinAt).hasDerivAt hm
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f g hxy (hs.continuousOn.mono hv) hh
  have hg := (he'' z (hu (Ioo_subset_Icc_self hz))).2
  change bounds _ _ (f y - f x) _
  rw [← (eq_div_iff (sub_pos.mpr hxy).ne').mp h]
  exact ⟨mul_le_mul_of_nonneg_right hg.1.le (sub_nonneg.mpr hxy.le),
    mul_le_mul_of_nonneg_right hg.2.le (sub_nonneg.mpr hxy.le)⟩

def center (b : ℝ) := (1+2*b)/8
def floor (K b : ℝ) := center b / (8*β K b)
def lower (K b : ℝ) := center b / (4*β K b)
def upper (K b : ℝ) := 4*center b / β K b

theorem center_pos (hb : 0 < b) : 0 < center b := by unfold center; positivity

theorem floor_pos (hb : 0 < b) (hp : 0 < β K b) : 0 < floor K b :=
  div_pos (center_pos hb) (by positivity)

theorem lower_pos (hb : 0 < b) (hp : 0 < β K b) : 0 < lower K b :=
  div_pos (center_pos hb) (by positivity)

theorem upper_pos (hb : 0 < b) (hp : 0 < β K b) : 0 < upper K b :=
  div_pos (mul_pos (by norm_num) (center_pos hb)) hp

end KineticCanards.Branch
