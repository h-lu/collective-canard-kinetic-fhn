module
public import Solution.Adapted
public import Solution.VoltageTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrating the voltage Taylor formula against an independent centered
increment. Only the first two signed moments and third absolute moment enter. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace KineticCanards

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}

theorem Test.lip (h : Test F) : ∃ L, LipschitzWith L F :=
  ContDiff.lipschitzWith_of_hasCompactSupport h.compact h.smooth (by simp)

theorem Test.sup_bound (h : Test F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |F p| ≤ C := by
  obtain ⟨C,hC⟩ := h.compact.exists_bound_of_continuous h.cont
  simp only [Real.norm_eq_abs] at hC
  exact ⟨C,(abs_nonneg _).trans (hC 0),hC⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → Plane} {Y : Ω → ℝ} {V : Plane → ℝ}

theorem Test.comp_int [IsFiniteMeasure P] (h : Test V) (hm : Measurable X) :
    Integrable (fun z => V (X z)) P := by
  obtain ⟨C,_,hC⟩ := h.sup_bound
  apply (integrable_const C).mono' (h.cont.measurable.comp hm).aestronglyMeasurable
  exact ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hC _

theorem shift_meas (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun z => shift (Y z) (X z)) :=
  (Driven.shift_cont (X := Prod.snd) (g := Prod.fst) continuous_snd continuous_fst).measurable.comp
    (hy.prodMk hx)

theorem Test.centered_error [IsProbabilityMeasure P] (hv : Test V) {L : ℝ≥0}
    (hL : LipschitzWith L (dV (dV V))) (hx : Measurable X) (hy : Measurable Y)
    (h : IndepFun X Y P) (h₁ : Integrable Y P) (h₂ : Integrable (fun z => Y z ^ 2) P)
    (h₃ : Integrable (fun z => |Y z| ^ 3) P) (h₀ : (∫ z, Y z ∂P) = 0) :
    |(∫ z, V (shift (Y z) (X z)) ∂P) - (∫ z, V (X z) ∂P) -
      (∫ z, Y z ^ 2 ∂P) / 2 * (∫ z, dV (dV V) (X z) ∂P)| ≤
      L * ∫ z, |Y z| ^ 3 ∂P := by
  have hd : Test (dV V) := hv.diff _
  have hdd : Test (dV (dV V)) := hd.diff _
  have hi := hv.comp_int (P := P) (shift_meas hx hy)
  have hj := hv.comp_int (P := P) hx
  have hl : IndepFun Y (fun z => dV V (X z)) P :=
    h.symm.comp measurable_id hd.cont.measurable
  have hq : IndepFun (fun z => Y z^2/2) (fun z => dV (dV V) (X z)) P :=
    h.symm.comp (φ := fun y => y^2/2) (by fun_prop) hdd.cont.measurable
  have hl' := hl.integrable_mul h₁ (hd.comp_int hx)
  have hq' := hq.integrable_mul (h₂.div_const 2) (hdd.comp_int hx)
  let R := fun z => V (shift (Y z) (X z)) - V (X z) - Y z*dV V (X z)
    - Y z^2/2*dV (dV V) (X z)
  have he : |∫ z, R z ∂P| ≤ L * ∫ z, |Y z|^3 ∂P := by
    rw [← Real.norm_eq_abs,← integral_const_mul]
    exact norm_integral_le_of_norm_le (h₃.const_mul L) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact hv.quadratic_error hL _ _)
  unfold R at he
  erw [integral_sub ((hi.sub hj).sub hl') hq',integral_sub (hi.sub hj) hl',integral_sub hi hj,
    hl.integral_fun_mul_eq_mul_integral h₁.1 (hd.comp_int hx).1,
    hq.integral_fun_mul_eq_mul_integral (h₂.div_const 2).1 (hdd.comp_int hx).1,
    integral_div,h₀,zero_mul,sub_zero] at he
  exact he
end

namespace Driven
open Wiener
def delta (D s t : ℝ) (z : Space) := increment D s t z.2

@[fun_prop] theorem delta_meas (D s t : ℝ) : Measurable (delta D s t) :=
  (measurable_inc _ _ _).comp measurable_snd

theorem snd_expect (q : Law) (F : Ω → ℝ) :
    (∫ z, F z.2 ∂product q) = ∫ ω, F ω ∂P := by
  let _ := q.property.1
  simp [product,integral_fun_snd]

theorem delta_moment (q : Law) {D s t : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) :
    (∫ z, |delta D s t z|^k ∂product q) = scale D s t ^ k * ∫ z, |z|^k ∂normal :=
  (snd_expect q (fun ω => |increment D s t ω| ^ k)).trans (inc_moment hD hs ht k)

theorem delta_int (q : Law) {D s t : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) :
    Integrable (fun z => |delta D s t z|^k) (product q) := by
  let _ := q.property.1
  exact (inc_integrable hD hs ht k).comp_snd _

theorem delta_zero (q : Law) {D s t : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ z, delta D s t z ∂product q) = 0 := by
  refine (snd_expect q (increment _ _ _)).trans ?_
  refine (inc_integral hD hs ht (f := fun y => y) measurable_id).trans ?_
  rw [integral_const_mul,normal,integral_id_gaussianReal,mul_zero]

theorem diffusion_step {K b ε D s t : ℝ} (h : Range K b ε) (a : ℝ) (hD : 0 ≤ D)
    (m : Signal) (q : Law) {V : Plane → ℝ} (hv : Test V) {L : ℝ≥0}
    (hL : LipschitzWith L (dV (dV V))) (hs : 0 ≤ s) (hst : s ≤ t) :
    |(∫ z, V (shift (delta D s t z) (random h a D m s z)) ∂product q) -
      (∫ z, V (random h a D m s z) ∂product q) -
      D*(t-s) * (∫ z, dV (dV V) (random h a D m s z) ∂product q)| ≤
      L * (scale D s t ^ 3 * ∫ z, |z|^3 ∂normal) := by
  let _ := q.property.1
  have ht := hs.trans hst
  have h₁ : Integrable (delta D s t) (product q) :=
    ((inc_memLp hD hs ht).integrable (by norm_num)).comp_snd _
  have h₂ : Integrable (fun z => delta D s t z ^ 2) (product q) := by
    simpa only [sq_abs] using delta_int q hD hs ht 2
  have he := hv.centered_error hL (random_meas h a m D hs) (delta_meas D s t)
    (state_independent h a D m q hs hst) h₁ h₂ (delta_int q hD hs ht 3) (delta_zero q hD hs ht)
  have hh : (∫ z, delta D s t z ^ 2 ∂product q) = 2*D*|t-s| :=
    (snd_expect q (fun ω => increment D s t ω ^ 2)).trans (inc_square hD hs ht)
  rwa [delta_moment q hD hs ht,hh,abs_of_nonneg (sub_nonneg.mpr hst),
    show 2*D*(t-s)/2 = D*(t-s) from by ring] at he

end Driven
end KineticCanards
