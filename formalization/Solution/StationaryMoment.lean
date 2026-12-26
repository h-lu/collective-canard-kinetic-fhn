module
public import Solution.ArcAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A drift inequality for two random variables of the same law.
Truncation is essential because the moment to be bounded is not yet
known to be finite. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ENNReal
namespace KineticCanards.Moments

variable {α : Type*} [MeasurableSpace α] {P : Measure α}

theorem fatou_bound {F : α → ℝ} {G : ℕ → α → ℝ} {C : ℝ}
    (hc : ∀ n, Integrable (G n) P) (hh : ∀ n x, 0 ≤ G n x)
    (ht : ∀ x, ∀ᶠ n in atTop, G n x = F x) (he : ∀ n, ∫ x, G n x ∂P ≤ C) :
    Integrable F P := by
  have hlim : ∀ᵐ x ∂P, Tendsto (fun n => G n x) atTop (𝓝 (F x)) :=
    ae_of_all _ fun x => EventuallyEq.tendsto (ht x)
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hc n).aestronglyMeasurable)
    hlim,?_⟩
  have h₁ : (∫⁻ x, ‖F x‖ₑ ∂P) ≤ liminf (fun n => ∫⁻ x, ‖G n x‖ₑ ∂P) atTop := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_liminf_le'
      (fun n => (hc n).aemeasurable.eNorm))
    filter_upwards [hlim] with x hx using hx.eNorm.liminf_eq.symm
  exact lt_of_le_of_lt h₁ (by
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C))
    apply liminf_le_of_le
    · isBoundedDefault
    intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    apply hn.trans
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hc n)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hh n _)] using he n)


theorem stationary_drift [IsProbabilityMeasure P] {X Y : α → Plane} {q : Law}
    (hx : MeasurePreserving X P q.val) (hy : MeasurePreserving Y P q.val)
    {F : Plane → ℝ} (hf : Measurable F) (hp : ∀ p, 0 ≤ F p)
    {B : α → ℝ} (hb : Integrable B P) (hn : ∀ z, 0 ≤ B z)
    (hd : ∀ z, F (Y z) ≤ F (X z)/2+B z) :
    Integrable F q.val ∧ (∫ p, F p ∂q.val) ≤ 2*∫ z, B z ∂P := by
  let : IsProbabilityMeasure _ := q.property.1
  let U := fun (n : ℕ) p => min (F p) (n:ℝ)
  have hi (n : ℕ) : Integrable (U n) q.val :=
    Integrable.of_bound (hf.min measurable_const).aestronglyMeasurable (n:ℝ)
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hp p) (by positivity))]
        exact min_le_right _ _)
  let G := fun n z => U n (X z) - U n (Y z) + B z
  let V := fun z => F (X z)-F (Y z)+B z
  have hh (n : ℕ) : Integrable (G n) P ∧ (∫ z, G n z ∂P) ≤ ∫ z, B z ∂P := by
    obtain ⟨h₁,e₁⟩ := Rise.pull_integral hx (hi n)
    obtain ⟨h₂,e₂⟩ := Rise.pull_integral hy (hi n)
    have h : Integrable (fun z => U n (X z) - U n (Y z)) P := h₁.sub h₂
    refine ⟨h.add hb,?_⟩
    unfold G
    rw [integral_add h hb,integral_sub h₁ h₂,e₁,e₂,sub_self,zero_add]
  have hg : Integrable V P := by
    apply fatou_bound (fun n => (hh n).1) _ _ (fun n => (hh n).2)
    · intro n z
      unfold G U
      rcases le_total (F (X z)) (n:ℝ) with h | h
      · rw [min_eq_left h]
        linarith [hp (X z),hd z,min_le_left (F (Y z)) (n:ℝ)]
      · rw [min_eq_right h]
        linarith [hn z,min_le_right (F (Y z)) (n:ℝ)]
    · intro z
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (max (F (X z)) (F (Y z))))] with n hn
      simp only [G,U,V,min_eq_left (le_max_left _ _ |>.trans hn),
        min_eq_left (le_max_right _ _ |>.trans hn)]
  have hq : Integrable F q.val := by
    rw [← hx.map_eq,integrable_map_measure hf.aestronglyMeasurable hx.aemeasurable]
    apply (hg.const_mul 2).mono' (hf.comp hx.measurable).aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (hp _)]
    unfold V
    linarith [hd z]
  obtain ⟨h₁,e₁⟩ := Rise.pull_integral hx hq
  obtain ⟨h₂,e₂⟩ := Rise.pull_integral hy hq
  have ht : Integrable (fun z => F (X z)/2+B z) P := (h₁.div_const _).add hb
  have he := integral_mono h₂ ht hd
  rw [integral_add (h₁.div_const _) hb,integral_div,e₁,e₂] at he
  exact ⟨hq,by linarith⟩

end KineticCanards.Moments
