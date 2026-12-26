module
public import Solution.SlowPrimitive
import Mathlib.Tactic.Ring

/-! Convergence of actual elapsed times on moving physical time intervals. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards

/-- Information along an actual flight. The velocity H is the rescaled
recovery drift. It need not be the derivative of the voltage graph. -/
structure Flight (u v : ℝ) (W Q E T : ℝ → ℝ) (Z Y H : ℝ → ℝ → ℝ) : Prop where
  arc : ∀ᶠ ε in 𝓝[>] 0,
    E ε < T ε ∧ Z ε (E ε) = u ∧ Z ε (T ε) = v ∧ ∀ t ∈ Icc (E ε) (T ε),
      Z ε t ∈ Icc u v ∧ HasDerivAt (Y ε) (ε * H ε t) t
  reference : ∀ τ : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] 0, τ ε ∈ Icc (E ε) (T ε)) →
    Tendsto (fun ε => Y ε (τ ε) - W (Z ε (τ ε))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε => H ε (τ ε) - Q (Z ε (τ ε))) (𝓝[>] 0) (𝓝 0)

namespace Flight
variable {u v : ℝ} {W Q E T : ℝ → ℝ} {Z Y H : ℝ → ℝ → ℝ} (h : Flight u v W Q E T Z Y H)
include h

theorem endpoint {τ : ℝ → ℝ} {z : ℝ}
    (ht : ∀ᶠ ε in 𝓝[>] 0, τ ε ∈ Icc (E ε) (T ε) ∧ Z ε (τ ε) = z) :
    Tendsto (fun ε => Y ε (τ ε)) (𝓝[>] 0) (𝓝 (W z)) := by
  have hh := (h.reference τ (ht.mono fun _ hx => hx.1)).1.add_const (W z)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [ht] with ε hε
  simp [hε.2]

theorem primitive_mvt {F g : ℝ → ℝ} (hd : ∀ y, HasDerivAt F (g y) y) :
    ∃ τ : ℝ → ℝ, ∀ᶠ ε in 𝓝[>] 0, τ ε ∈ Icc (E ε) (T ε) ∧
      F (Y ε (T ε)) - F (Y ε (E ε)) =
        ε * (T ε - E ε) * (g (Y ε (τ ε)) * H ε (τ ε)) := by
  apply eventually_witness (p := fun ε t => t ∈ Icc (E ε) (T ε) ∧
    F (Y ε (T ε)) - F (Y ε (E ε)) = ε * (T ε - E ε) * (g (Y ε t) * H ε t))
  filter_upwards [h.arc] with ε hε
  have hc : ∀ t ∈ Icc (E ε) (T ε),
      HasDerivAt (F ∘ Y ε) (g (Y ε t) * (ε * H ε t)) t :=
    fun t ht => (hd _).comp _ (hε.2.2.2 t ht).2
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (F ∘ Y ε)
    (fun t => g (Y ε t) * (ε * H ε t)) hε.1
    (fun t ht => (hc _ ht).continuousAt.continuousWithinAt)
    (fun t ht => hc t (Ioo_subset_Icc_self ht))
  refine ⟨t,Ioo_subset_Icc_self ht,?_⟩
  simp only [Function.comp_apply] at he
  rw [← (eq_div_iff (sub_ne_zero.mpr hε.1.ne')).mp he]
  ring

theorem elapsed {dW : ℝ → ℝ} (hu : u < v) (hw : ∀ z, HasDerivAt W (dW z) z)
    (hinj : InjOn W (Icc u v)) (hq : Continuous Q)
    (hn : ∀ z ∈ Icc u v, Q z ≠ 0) (hi : IntegrableOn (fun z => dW z / Q z) (Icc u v)) :
    Tendsto (fun ε => ε * (T ε - E ε)) (𝓝[>] 0) (𝓝 (∫ z in Icc u v, dW z / Q z)) := by
  obtain ⟨F,g,hg,hd,hgq,he⟩ := time_primitive hu hw hinj hq hn hi
  have hc := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have h₀ := h.endpoint (τ := E) (z := u)
    (h.arc.mono fun _ hx => ⟨left_mem_Icc.mpr hx.1.le,hx.2.1⟩)
  have h₁ := h.endpoint (τ := T) (z := v)
    (h.arc.mono fun _ hx => ⟨right_mem_Icc.mpr hx.1.le,hx.2.2.1⟩)
  have hf := (hc.continuousAt.tendsto.comp h₁).sub (hc.continuousAt.tendsto.comp h₀)
  obtain ⟨τ,hτ⟩ := h.primitive_mvt hd
  have ht := hτ.mono fun _ hx => hx.1
  obtain ⟨hy,hh⟩ := h.reference τ ht
  let M := fun p : (ℝ × ℝ) × ℝ => g (p.1.1 + W p.2) * (p.1.2 + Q p.2)
  have hm : Continuous M := by
    have hW := continuous_iff_continuousAt.mpr fun z => (hw z).continuousAt
    unfold M
    fun_prop
  have hs := tendsto_on_compact (v := fun ε => Z ε (τ ε)) isCompact_Icc hm
    (c := 1) (fun z hz => by simpa [M] using hgq z hz) (hy.prodMk_nhds hh)
    ((h.arc.and ht).mono fun ε hx => (hx.1.2.2.2 (τ ε) hx.2).1)
  simp only [M, sub_add_cancel] at hs
  have hr := hf.div hs one_ne_zero
  rw [div_one, he] at hr
  apply hr.congr'
  filter_upwards [hτ,hs.eventually_ne one_ne_zero] with ε hε hnz
  simp only [Pi.div_apply, Function.comp_apply, hε.2, mul_div_cancel_right₀ _ hnz]

end Flight
end KineticCanards
