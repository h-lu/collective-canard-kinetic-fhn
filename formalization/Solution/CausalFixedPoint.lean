module
public import Solution.DrivenContract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A causal fixed point on the half-line from weighted contractions on
finite intervals. No growth or boundedness at infinity is imposed on the mean. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology NNReal
namespace KineticCanards.Driven

def Contractive (c : ℝ) (F : Signal → Signal) : Prop :=
  ∀ (m n : Signal) (t R : ℝ), 0 ≤ t → 0 ≤ R →
    (∀ s ∈ Icc 0 t, |m s - n s| ≤ R * exp (c*s)) →
    |F m t - F n t| ≤ R/2 * exp (c*t)

namespace Contractive
variable {T c : ℝ} {F : Signal → Signal}

def extend (c : ℝ) (hT : 0 ≤ T) (m : C(Icc 0 T,ℝ)) : Signal :=
  ⟨fun s => m (projIcc _ _ hT s) * exp (c*s),
    (m.continuous.comp continuous_projIcc).mul (by fun_prop)⟩

def iterate (c : ℝ) (F : Signal → Signal) (hT : 0 ≤ T)
    (m : C(Icc 0 T,ℝ)) : C(Icc 0 T,ℝ) :=
  ⟨fun s => F (extend c hT m) s / exp (c*s),by fun_prop (disch := intro x; positivity)⟩

theorem contracting (h : Contractive c F) (hT : 0 ≤ T) :
    ContractingWith (1/2) (iterate c F hT) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun m n => ?_)⟩
  apply (ContinuousMap.dist_le (by positivity)).mpr
  rintro ⟨t,ht⟩
  have he := h (extend c hT m) (extend c hT n) t (dist m n) ht.1 dist_nonneg
    (fun s _ => by
      change |m _ * _ - n _ * _| ≤ _
      rw [← sub_mul,abs_mul,abs_of_pos (exp_pos _),← Real.dist_eq]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.dist_apply_le_dist _) (exp_pos _).le)
  rw [Real.dist_eq]
  change |F (extend c hT m) t / exp (c*t) - F (extend c hT n) t / exp (c*t)| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (exp_pos _), div_le_iff₀ (exp_pos _)]
  norm_num
  linarith

theorem finite (h : Contractive c F) (hT : 0 ≤ T) :
    ∃ m : Signal, EqOn (F m) m (Icc 0 T) := by
  obtain ⟨m,hm,_⟩ := (h.contracting hT).exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨extend c hT m,?_⟩
  intro t ht
  have h₁ := DFunLike.congr_fun hm (⟨t,ht⟩ : Icc 0 T)
  change F (extend c hT m) t / exp (c*t) = m ⟨t,ht⟩ at h₁
  rw [div_eq_iff (exp_ne_zero _)] at h₁
  change F (extend c hT m) t = m (projIcc _ _ hT t) * exp (c*t)
  rwa [projIcc_of_mem hT ht]

theorem agree (h : Contractive c F) {m n : Signal} (hT : 0 ≤ T)
    (hm : EqOn (F m) m (Icc 0 T)) (hn : EqOn (F n) n (Icc 0 T)) :
    EqOn m n (Icc 0 T) := by
  let g := fun t => |m t-n t| / exp (c*t)
  have hc : Continuous g := by unfold g; fun_prop (disch := intro x; positivity)
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc.continuousOn
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) : |m t-n t| ≤ g s * exp (c*t) :=
    (div_le_iff₀ (exp_pos _)).mp (hmax ht)
  have h₀ : 0 ≤ g s := div_nonneg (abs_nonneg _) (exp_pos _).le
  have h₁ := h m n s (g s) hs.1 h₀ (fun r hr => hb r ⟨hr.1,hr.2.trans hs.2⟩)
  rw [hm hs,hn hs,← div_le_iff₀ (exp_pos _)] at h₁
  have he : g s ≤ g s/2 := h₁
  have hz : g s = 0 := by linarith
  intro t ht
  have hv := hb t ht
  rw [hz,zero_mul] at hv
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hv)

theorem fixed (h : Contractive c F) :
    ∃ m : Signal, EqOn (F m) m (Ici 0) ∧
      ∀ n : Signal, EqOn (F n) n (Ici 0) → EqOn n m (Ici 0) := by
  have hex (T : ℝ) := h.finite (le_max_right T 0)
  choose y hy using hex
  let M := fun s => y s (max s 0)
  have ha (T s : ℝ) (hs : max s 0 ≤ max T 0) : M s = y T (max s 0) :=
    h.agree (le_max_right s 0) (hy s) ((hy T).mono (Icc_subset_Icc_right hs))
      (right_mem_Icc.mpr (le_max_right s 0))
  have hc : Continuous M := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hloc : M =ᶠ[𝓝 s] (fun t => y (s+1) (max t 0)) := by
      filter_upwards [gt_mem_nhds (show s < s+1 by linarith)] with t ht
      exact ha (s+1) t (max_le_max ht.le le_rfl)
    exact ((y (s+1)).continuous.comp (continuous_id'.max continuous_const)).continuousAt.congr hloc.symm
  let m : Signal := ⟨M,hc⟩
  have hm : EqOn (F m) m (Ici 0) := by
    intro t ht
    have he := h m (y t) t 0 ht le_rfl (fun s hs => by
      change |M s - _| ≤ _
      rw [ha t s (max_le_max hs.2 le_rfl),max_eq_left hs.1]
      simp)
    have he' : F m t = F (y t) t := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using he))
    rw [he',hy t (show t ∈ Icc 0 (max t 0) from ⟨ht,le_max_left _ _⟩)]
    change _ = y t (max t 0)
    rw [max_eq_left ht]
  exact ⟨m,hm,fun n hn t ht => h.agree ht (hn.mono Icc_subset_Ici_self)
    (hm.mono Icc_subset_Ici_self) (right_mem_Icc.mpr ht)⟩

end Contractive
end KineticCanards.Driven
