module
public import Solution.LevelTransverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Upgrade the finite-time lower bound to the exact distance from the
whole orbit, including arbitrarily small positive shifts. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards
open Rise Gibbs

theorem Rise.orbit_algebra {γ ε W d Z Y : ℝ} (hg : 0 < γ) (hγ : γ ≤ 1/2)
    (he : 0 < ε) (hs : 256/γ*ε ≤ 1) (hd : 0 ≤ d)
    (hz : W/16 ≤ Z) (hy : Y ≤ 8*ε/γ*W)
    (hh : 256/γ*ε*Z ≤ Y + (1+2*(256/γ)*ε)*d) : ε*W ≤ d := by
  have h₁ := mul_le_mul_of_nonneg_right hs hd
  have h₂ := mul_le_mul_of_nonneg_left hz (show 0 ≤ 256/γ*ε by positivity)
  have h₃ : 8*ε/γ*W ≤ 3*d := by
    have hj : 256/γ*ε*(W/16) = 2*(8*ε/γ*W) := by ring
    linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ hg] at h₃
  linarith [mul_le_mul_of_nonneg_left hγ hd]

namespace Cycle.periodic

variable {K b a ε R t₁ t₂ m γ c : ℝ} {g : Geometry} {q : Cycle}
    {hK : 128 ≤ K} {hd : 0 < q.D}

theorem expand (hq : q.periodic g K b a ε R) (A : Rates K b ε γ)
    (hi : t₁ ∈ Ioo 0 q.peak) (ho : t₂ ∈ Ioo 0 q.peak) (ht : t₁ ≤ t₂)
    (hp : Band hK hd γ (t₂-t₁) (fun t => q.μ (t+t₁)))
    (hu : 1 ≤ sensitivity K q.D m (Tilt.graph K q.D m) (q.μ t₂))
    (hs : 256/γ*ε ≤ 1) (hQ : 0 < x (q.μ t₁)+a-b*y (q.μ t₁))
    (hv : 256/γ*((3*K+2)*W₂ (q.μ t₂) (base hK hd m)) <
      x (q.μ t₂)+a-b*y (q.μ t₂))
    (hexp : exp (c/ε) ≤ ε*exp (γ/2*(t₂-t₁))) :
    q.expansion K b a ε c t₁ t₂ := by
  let T := t₂-t₁
  have hT : 0 ≤ T := sub_nonneg.mpr ht
  have hε := A.slow.1
  have hg := A.positive
  have hr : Driven.Range K b ε := ⟨hK,A.damp,Ioc_subset_Icc_self A.slow⟩
  have hw := Driven.well_posed hr a hd.le
  obtain ⟨d₁,hd₁,h₁⟩ := hq.off_shift hε hw hi hQ
  obtain ⟨d₂,hd₂,h₂⟩ := hq.level_distance hε hw ho hK hd
    (by positivity : 0 < 256/γ) hv
  intro hMax hmax
  have hc : Continuous (fun h => 2*h*exp (quick K*T)) := by fun_prop
  have h₀ : 2*0*exp (quick K*T) < min d₂ (margin K γ) :=
    by simpa using lt_min hd₂ (margin_pos hK hg)
  obtain ⟨h,hh,hh',hc'⟩ := ((show ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 hMax from
    Ioo_mem_nhdsGT hmax).and ((show ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 d₁ from
    Ioo_mem_nhdsGT hd₁).and (((hc.tendsto 0).eventually
      (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds))).exists
  have hh₀ := hh.1
  let μ := fun r => q.μ (r+t₁)
  obtain ⟨ν,hν,hf⟩ := Driven.forward_exists hr a hd.le (shifted h (q.μ t₁))
  have hμ : FP K b a ε q.D (Ici 0) μ :=
    hq.2.2.2.1.restart .entire (subset_univ _)
  obtain ⟨X,Y,H⟩ := pair_exists hr hd.le hf hμ (h := h) (by simpa [μ] using hν)
  have hc₁ := (lt_min_iff.mp hc').1
  have hc₂ := (lt_min_iff.mp hc').2
  have he : μ T = q.μ t₂ := by simp [μ,T]
  have hs' := (H.small hK A.damp A.slow hh₀ hT).trans_lt hc₁
  rw [he] at hs'
  obtain ⟨W,hW,hW',hz,hy,hx⟩ := H.growth A hf hμ hp hh₀ hc₂.le hT
  have hwp := (mul_pos (exp_pos _) hh₀).trans_le hW
  have hyy := H.second T hT
  unfold delta at hz
  rw [he] at hz hy hyy
  have hl := level_compare hK hd (m := m) rfl (H.first T hT) hyy hx hwp.le hW' hu
  have hbound := orbit_algebra hg A.size hε hs (hq.distance_nonneg (ν T))
    (by linarith [(abs_le.mp hl).1,le_abs_self (level K q.D m (Tilt.graph K q.D m) (ν T) -
      level K q.D m (Tilt.graph K q.D m) (q.μ t₂))]) hy (h₂ _ hs')
  have hi' : t₁ ∈ Icc 0 q.P := ⟨hi.1.le,hi.2.le.trans hq.2.1.2.le⟩
  have hu' := q.distance_shift_le hi' hh₀.le
  refine ⟨h,hh,ν,by rw [hν,shifted_val],hf,by rw [hν]; exact h₁ h hh',
    by rw [hν]; exact hu',?_⟩
  rw [hν]
  apply (mul_le_mul_of_nonneg_left hu' (exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_right hexp hh₀.le).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hW hε.le).trans hbound

end Cycle.periodic
end KineticCanards
