module
public import Solution.DrivenField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! An integrated estimate with no maximum of the noise path on the right.
This form only needs moments of each individual Brownian increment. -/
@[expose] public section
noncomputable section
open Set Filter Metric MeasureTheory Real
open scoped Topology InnerProductSpace
namespace KineticCanards.Driven

theorem energy_integral {u u' : ℝ → Plane} {g : ℝ → ℝ} {t T : ℝ}
    (ht : t ∈ Icc 0 T) (hg : Continuous g) (hpos : ∀ s, 0 ≤ g s)
    (hc : ContinuousOn u (Icc 0 t))
    (hd : ∀ s ∈ Ico 0 t, HasDerivWithinAt u (u' s) (Ici s) s)
    (he : ∀ s ∈ Ico 0 t, 2 * ⟪u s,u' s⟫_ℝ ≤ 2 * ‖u s‖^2 + g s) :
    ‖u t‖^2 ≤ exp (2*T) * (‖u 0‖^2 + ∫ s in Icc 0 T, g s) := by
  let F := fun s => exp (-(2*s)) * ‖u s‖^2
  let F' := fun s => exp (-(2*s)) * (-2 * ‖u s‖^2 + 2 * ⟪u s,u' s⟫_ℝ)
  let G := fun s => ‖u 0‖^2 + ∫ v in (0:ℝ)..s, g v
  have hG (s : ℝ) : HasDerivAt G (g s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _
  have hF (s : ℝ) (hs : s ∈ Ico 0 t) : HasDerivWithinAt F (F' s) (Ici s) s := by
    have h := (((hasDerivAt_id' s).const_mul 2).neg.exp.hasDerivWithinAt (s := Ici s)).mul
      (hd s hs).norm_sq
    convert! h using 1
    unfold F'
    simp only [Pi.neg_apply]
    ring
  have hle : F t ≤ G t := by
    apply image_le_of_deriv_right_le_deriv_boundary
      ((show Continuous (fun s : ℝ => exp (-(2*s))) by fun_prop).continuousOn.mul
        (hc.norm.pow 2)) hF (by simp [G])
      (fun s _ => (hG s).continuousAt.continuousWithinAt)
      (fun s _ => (hG s).hasDerivWithinAt) _ (right_mem_Icc.mpr ht.1)
    intro s hs
    have h₁ : exp (-(2*s)) ≤ 1 := exp_le_one_iff.mpr (by linarith [hs.1])
    have h₂ : -2*‖u s‖^2 + 2 * ⟪u s,u' s⟫_ℝ ≤ g s := by linarith [he s hs]
    exact (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans
      (mul_le_of_le_one_left (hpos s) h₁)
  have hG' : G t ≤ ‖u 0‖^2 + ∫ s in Icc 0 T, g s := by
    unfold G
    rw [intervalIntegral.integral_of_le ht.1]
    exact add_le_add_right (setIntegral_mono_set (s := Ioc 0 t) (t := Icc 0 T) hg.continuousOn.integrableOn_Icc
      (ae_of_all _ hpos) (Eventually.of_forall (fun _ (h : _ ∈ Ioc (0 : ℝ) t) => ⟨h.1.le,h.2.trans ht.2⟩))) _
  have hF' : exp (-(2*T)) * ‖u t‖^2 ≤ F t :=
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [ht.2])) (sq_nonneg _)
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)] at hF'
  exact hF'.trans (mul_le_mul_of_nonneg_left (hle.trans hG') (exp_pos _).le)

theorem energy_split {p q F G H : Plane}
    (h : 2 * ⟪p-q,F-H⟫_ℝ ≤ ‖p-q‖^2) :
    2 * ⟪p-q,F-G⟫_ℝ ≤ 2 * ‖p-q‖^2 + ‖H-G‖^2 := by
  have ha := sq_nonneg ‖(p-q)-(H-G)‖
  rw [norm_sub_sq_real] at ha
  rw [show F-G = F-H+(H-G) by abel,inner_add_right]
  linarith

variable {K b a ε : ℝ} {m g : ℝ → ℝ} {p : Plane}

theorem energy_zero (h : Range K b ε) (a m g : ℝ) (p : Plane) :
    2 * ⟪p, drift K b a ε m g p⟫_ℝ ≤ 2 * ‖p‖^2 + ‖drift K b a ε m g 0‖^2 := by
  simpa only [sub_zero] using energy_split (G := 0) (dissipative h a m g p 0)

theorem vector_zero_cont (K b a ε : ℝ) (hm : Continuous m) (hg : Continuous g) :
    Continuous (fun t => ‖vector K b a ε m g t 0‖^2) := by
  obtain ⟨_,_,_,hc⟩ := local_vector K b a ε hm hg 0 1
  exact (hc 0).norm.pow 2

def envelope (K b a ε : ℝ) (m g : ℝ → ℝ) (T : ℝ) (p : Plane) :=
  exp (2*T) * (‖p‖^2 + ∫ s in Icc 0 T, ‖vector K b a ε m g s 0‖^2)

theorem bounded (h : Range K b ε) (a : ℝ) (hm : Continuous m) (hg : Continuous g) (p : Plane) :
    Moving.Bounded (vector K b a ε m g) p := by
  intro T _
  refine ⟨√(envelope K b a ε m g T p),?_⟩
  intro t ht u hu
  apply Real.le_sqrt_of_sq_le
  have he := energy_integral (u := u) (u' := fun s => vector K b a ε m g s (u s)) ht
    (vector_zero_cont _ _ _ _ hm hg) (fun _ => sq_nonneg _)
    (fun s hs => (hu.2 s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hu.2 s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s _ => energy_zero h _ _ _ _)
  rw [hu.1] at he
  exact he

theorem exists_solution (h : Range K b ε) (a : ℝ) (hm : Continuous m) (hg : Continuous g)
    (p : Plane) : ∃ u, Moving.Solves (vector K b a ε m g) p u :=
  (local_vector _ _ _ _ hm hg).global (bounded h _ hm hg p)

end KineticCanards.Driven
