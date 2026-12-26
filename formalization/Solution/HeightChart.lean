module
public import Solution.ChangeExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A smooth desingularization of the rise at the left fold. -/
@[expose] public section
noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology ContDiff
namespace KineticCanards.Variance
variable {K b u l s A : ℝ}

open EvenDescent (right right_deriv right_smooth)
variable {σ : ℝ}

variable {z R : ℝ}

structure Height (K : ℝ) where
  H : Surface
  smooth : ContDiff ℝ ∞ H
  rise : ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z, z^2*H (σ,z) = Tilt.rise K (σ^2) z

theorem height_exists (hK : 128 ≤ K) : Nonempty (Height K) := by
  obtain ⟨f,hf,he⟩ := smooth_fold hK
  let F := fun p : ℝ × ℝ => Tilt.signedGraph K (p.1,f p.1+p.2)
  have hs : ContDiff ℝ ∞ F := (Tilt.signedGraph_smooth hK).comp
    (contDiff_fst.prodMk ((hf.comp contDiff_fst).add contDiff_snd))
  refine ⟨⟨divided (divided F),divided_smooth (divided_smooth hs),?_⟩⟩
  filter_upwards [he] with σ h
  have hd : HasDerivAt (fun t => F (σ,t)) 0 0 := by
    have ht : HasDerivAt (fun v => Tilt.signedGraph K (σ,v))
        (Tilt.slope K (σ,f σ + 0)) (f σ + 0) := right_deriv (Tilt.signedGraph_smooth hK) _ _
    have hm := ht.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (f σ))
    simpa only [add_zero,h.2,zero_mul] using! hm
  have hz : divided F (σ,0) = 0 := (divided_zero F σ).trans ((right_deriv hs σ 0).unique hd)
  have hF (z : ℝ) : F (σ,z) = Tilt.graph K (σ^2) (Tilt.fold K (σ^2)+z) := by
    unfold F Tilt.graph
    rw [h.1,sqrt_sq_eq_abs]
    rcases le_total 0 σ with h'|h'
    · rw [abs_of_nonneg h']
    · rw [abs_of_nonpos h',Tilt.signedGraph_even hK]
  intro z
  rw [sq,mul_assoc,divided_eq (divided_smooth hs),hz,sub_zero,divided_eq hs,hF,hF,add_zero]
  rfl

namespace Height
variable (H : Height K)

theorem cubic (hK : 128 ≤ K) (z : ℝ) : H.H (0,z) = 1-z/3 := by
  have hh (v : ℝ) (hv : v ≠ 0) : H.H (0,v) = 1-v/3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hv)
    rw [H.rise.self_of_nhds,zero_pow (by decide),Tilt.rise_cubic hK]
    ring
  by_cases hz : z = 0
  · subst z
    exact tendsto_nhds_unique_of_eventuallyEq
      (((along_smooth H.smooth 0).continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
      (((show Continuous (fun v : ℝ => 1-v/3) by fun_prop).tendsto 0).mono_left
        nhdsWithin_le_nhds) (show along H.H 0 =ᶠ[𝓝[>] 0] (fun v => 1-v/3) from
          eventually_mem_nhdsWithin.mono fun _ hv => hh _ (mem_Ioi.mp hv).ne')
  exact hh z hz

def root (p : ℝ × ℝ) := √(clip (1/8) (H.H p))
def raw (p : ℝ × ℝ) := p.2*H.root p

theorem root_pos (p : ℝ × ℝ) : 0 < H.root p :=
  sqrt_pos.mpr ((by norm_num : (0:ℝ) < 1/8).trans_le (clip_lower (by norm_num) _))

theorem root_smooth : ContDiff ℝ ∞ H.root :=
  ((clip_smooth _).comp H.smooth).sqrt fun _ => (lt_of_lt_of_le
    (by norm_num : (0:ℝ) < 1/8) (clip_lower (by norm_num) _)).ne'

theorem raw_smooth : ContDiff ℝ ∞ H.raw := contDiff_snd.mul H.root_smooth

theorem raw_square (hK : 128 ≤ K) (hr : R < 2) :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Icc (-1:ℝ) R,
      H.raw (σ,z)^2 = Tilt.rise K (σ^2) z ∧ H.root (σ,z)^2 = H.H (σ,z) := by
  have hu : ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Icc (-1:ℝ) R, 2*(1/8) < H.H (σ,z) := by
    apply uniform_lt isCompact_Icc continuous_const H.smooth.continuous
    intro z hz
    rw [H.cubic hK]
    linarith [hz.2]
  filter_upwards [H.rise,hu] with σ he ht
  intro z hz
  have h₀ : H.root (σ,z)^2 = H.H (σ,z) := by
    rw [root,clip_eq (by norm_num) (ht z hz).le,sq_sqrt (by linarith [ht z hz])]
  exact ⟨by rw [raw,mul_pow,h₀,he],h₀⟩

end Height
end KineticCanards.Variance
