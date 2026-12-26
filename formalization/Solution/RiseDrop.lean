module
public import Solution.RiseFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Selection of the first relative drop after a maximum of the
exponentially discounted voltage gap. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace KineticCanards.Rise

variable {F S : ℝ → ℝ} {l r T g h : ℝ}

theorem first_drop (hlr : l ≤ r) (hc : ContinuousOn F (Icc l r))
    (hl : h < F l) (hr : F r ≤ h) :
    ∃ t ∈ Icc l r, F t = h ∧ ∀ v ∈ Icc l t, h ≤ F v := by
  let A := {v | v ∈ Icc l r ∧ F v ≤ h}
  have ha : IsCompact A := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le hc continuousOn_const) (fun _ hv => hv.1)
  obtain ⟨t,ht,hm⟩ := ha.exists_isMinOn ⟨r,right_mem_Icc.mpr hlr,hr⟩ continuous_id'.continuousOn
  have he : F t = h := by
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht.1.1
      (hc.mono (Icc_subset_Icc le_rfl ht.1.2)) (show h ∈ Icc (F t) (F l) from ⟨ht.2,hl.le⟩)
    have ht' : t = s := le_antisymm (hm ⟨⟨hs.1,hs.2.trans ht.1.2⟩,he.le⟩) hs.2
    exact (congrArg F ht').trans he
  refine ⟨t,ht.1,he,?_⟩
  intro v hv
  by_contra! hn
  have he' : t = v := le_antisymm (hm ⟨⟨hv.1,hv.2.trans ht.1.2⟩,hn.le⟩) hv.2
  exact hn.ne (he' ▸ he)

theorem positive_until (hT : 0 ≤ T) (hc : ContinuousOn F (Icc 0 T))
    (hh : 0 < F 0) :
    ∃ t ∈ Icc 0 T, (t = T ∨ F t = F 0/8) ∧ ∀ v ∈ Icc 0 t, 0 ≤ F v := by
  by_cases hp : ∀ v ∈ Icc 0 T, 0 ≤ F v
  · exact ⟨T,right_mem_Icc.mpr hT,Or.inl rfl,hp⟩
  push Not at hp
  obtain ⟨v,hv,hv'⟩ := hp
  obtain ⟨t,ht,he,ht'⟩ := first_drop hv.1 (hc.mono (Icc_subset_Icc le_rfl hv.2))
    (show F 0/8 < F 0 by linarith) (by linarith)
  exact ⟨t,⟨ht.1,ht.2.trans hv.2⟩,Or.inr he,fun s hs => (by linarith [ht' s hs])⟩

structure Drop (S : ℝ → ℝ) (g R u t : ℝ) : Prop where
  seed : S 0 ≤ R
  start : u ∈ Icc 0 t
  peak : S u = wave g R u
  end_eq : S t = wave g R t / 8
  below : Under S g R t
  positive : ∀ r ∈ Icc 0 t, 0 ≤ S r
  above : ∀ r ∈ Icc u t, wave g R r / 8 ≤ S r

theorem select_drop (hc : ContinuousOn S (Ici 0)) (hh : 0 < S 0) (hT : 0 ≤ T) (g : ℝ) :
    (∃ R, S 0 ≤ R ∧ Under S g R T ∧ wave g R T/8 ≤ S T) ∨
    ∃ R u t, t ≤ T ∧ Drop S g R u t := by
  let F := fun v => S v/exp (g*v)
  have hf : ContinuousOn F (Icc 0 T) := (hc.mono Icc_subset_Ici_self).div
    (by fun_prop) (fun _ _ => (exp_pos _).ne')
  have hf₀ : F 0 = S 0 := by simp [F]
  obtain ⟨r,hr,he,hp⟩ := positive_until hT hf (hf₀.symm ▸ hh)
  obtain ⟨R,hR,hm,u,hu,hU⟩ := max_wave hc hr.1 g
  have hn (s : ℝ) (hs : s ∈ Icc 0 r) : 0 ≤ S s :=
    by simpa using (le_div_iff₀ (exp_pos (g*s))).mp (hp s hs)
  have ha : Under S g R r :=
    ⟨hr.1,fun s hs => by rw [abs_of_nonneg (hn s hs)]; exact hm s hs⟩
  have hk (s : ℝ) : R/8 ≤ F s ↔ wave g R s/8 ≤ S s := by
    unfold F
    rw [le_div_iff₀ (exp_pos _),div_mul_eq_mul_div,wave]
  by_cases hj : F r ≤ R/8
  · right
    have hru : R/8 < F u := by
      rw [show F u = R from (div_eq_iff (exp_pos _).ne').mpr hU]
      linarith
    obtain ⟨t,ht,he',ht'⟩ := first_drop hu.2 (hf.mono (Icc_subset_Icc hu.1 hr.2)) hru hj
    have ht₀ := hu.1.trans ht.1
    have het := (div_eq_iff (exp_pos (g*t)).ne').mp he'
    rw [div_mul_eq_mul_div] at het
    exact ⟨R,u,t,ht.2.trans hr.2,hR,⟨hu.1,ht.1⟩,hU,het,ha.sub ⟨ht₀,ht.2⟩,
      fun s hs => hn s ⟨hs.1,hs.2.trans ht.2⟩,fun s hs => (hk s).mp (ht' s hs)⟩
  · obtain rfl | he' := he
    · exact Or.inl ⟨R,hR,ha,(hk _).mp (le_of_not_ge hj)⟩
    · linarith

end KineticCanards.Rise
