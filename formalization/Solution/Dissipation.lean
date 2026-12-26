module

public import Solution.Continuation
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The trapping estimate of §2.1 for the whole family of planar fields.
The bound also supplies the compact set in the convergence argument.
-/

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology

namespace KineticCanards

theorem coord_deriv {u : ℝ → Plane} {s : Set ℝ} {t : ℝ} {p : Plane}
    (hu : HasDerivWithinAt u p s t) (i : Fin 2) :
    HasDerivWithinAt (fun r => u r i) (p i) s t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hu

@[simp] theorem field_voltage (c b a ε : ℝ) (z : Plane) :
    field c b a ε z 0 = c * z 0 - z 0 ^ 3 / 3 - z 1 := rfl

@[simp] theorem field_recovery (c b a ε : ℝ) (z : Plane) :
    field c b a ε z 1 = ε * (z 0 + a - b * z 1) := rfl

theorem field_smooth (c b a ε : ℝ) : ContDiff ℝ 1 (field c b a ε) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem plane_norm_sq (z : Plane) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

namespace Planar

def energy (ε : ℝ) (z : Plane) := ε * z 0 ^ 2 + z 1 ^ 2

def power (c b a ε : ℝ) (z : Plane) :=
  2 * ε * (c * z 0 ^ 2 - z 0 ^ 4 / 3 + a * z 1 - b * z 1 ^ 2)

theorem energy_deriv {c b a ε : ℝ} {u : ℝ → Plane} {t : ℝ} {s : Set ℝ}
    (hu : HasDerivWithinAt u (field c b a ε (u t)) s t) :
    HasDerivWithinAt (fun r => energy ε (u r)) (power c b a ε (u t)) s t := by
  unfold energy power
  convert (((coord_deriv hu 0).pow 2).const_mul ε).add ((coord_deriv hu 1).pow 2) using 1
  simp only [field_voltage, field_recovery]
  ring

def threshold (b a ε : ℝ) :=
  ε * (3 + a ^ 2 / (2 * b)) + 2 * (3 + a ^ 2 / (2 * b)) / b

theorem power_neg {c b a ε : ℝ} (hc : c ≤ 1) (hb : 0 < b) (hε : 0 < ε)
    {z : Plane} (h : threshold b a ε < energy ε z) : power c b a ε z < 0 := by
  apply mul_neg_of_pos_of_neg (by positivity : 0 < 2 * ε)
  by_contra! hn
  let C := 3 + a ^ 2 / (2 * b)
  have h₁ : c * z 0 ^ 2 - z 0 ^ 4 / 3 ≤ 3 - z 0 ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (z 0)), sq_nonneg (z 0 ^ 2 - 3)]
  have h₂ : a * z 1 - b * z 1 ^ 2 ≤ a ^ 2 / (2 * b) - b * z 1 ^ 2 / 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a - b * z 1)]
  have hx : z 0 ^ 2 ≤ C := by
    unfold C
    linarith [mul_nonneg hb.le (sq_nonneg (z 1))]
  have hy : z 1 ^ 2 ≤ 2 * C / b := by
    rw [le_div_iff₀ hb]
    unfold C
    linarith [sq_nonneg (z 0)]
  exact h.not_ge (add_le_add (mul_le_mul_of_nonneg_left hx hε.le) hy)

def limit (b a ε : ℝ) (p : Plane) := max (energy ε p) (threshold b a ε + 1)

def radius (b a ε : ℝ) (p : Plane) :=
  Real.sqrt (limit b a ε p / ε + limit b a ε p)

theorem trapping {c b a ε : ℝ} (hc : c ≤ 1) (hb : 0 < b) (hε : 0 < ε)
    {p : Plane} {u : ℝ → Plane} {T : ℝ} (hT : 0 ≤ T) (h0 : u 0 = p)
    (hu : ContinuousOn u (Icc 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (field c b a ε (u t)) (Ici t) t) :
    u T ∈ closedBall (0 : Plane) (radius b a ε p) := by
  have he : Continuous (energy ε) := by unfold energy; fun_prop
  have hinit : energy ε (u 0) ≤ limit b a ε p := h0 ▸ le_max_left _ _
  have hball : energy ε (u T) ≤ limit b a ε p := by
    apply image_le_of_deriv_right_lt_deriv_boundary (f := fun t => energy ε (u t))
      (f' := fun t => power c b a ε (u t)) (he.comp_continuousOn hu)
      (fun t ht => energy_deriv (hd t ht)) (B := fun _ => limit b a ε p)
      (B' := fun _ => 0) hinit (fun t => hasDerivAt_const t _) _ (right_mem_Icc.mpr hT)
    intro t _ ht
    apply power_neg hc hb hε
    rw [ht]
    exact lt_max_of_lt_right (by linarith)
  have hx : u T 0 ^ 2 ≤ limit b a ε p / ε := by
    rw [le_div_iff₀ hε]
    unfold energy at hball
    nlinarith [sq_nonneg (u T 1)]
  have hy : u T 1 ^ 2 ≤ limit b a ε p := by
    unfold energy at hball
    linarith [mul_nonneg hε.le (sq_nonneg (u T 0))]
  rw [mem_closedBall, dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [plane_norm_sq]
  exact add_le_add hx hy

theorem trajectory_bounded {c b a ε : ℝ} (hc : c ≤ 1) (hb : 0 < b) (hε : 0 < ε)
    {p : Plane} {u : ℝ → Plane} (hu : trajectory (field c b a ε) p u) :
    MapsTo u (Ici 0) (closedBall (0 : Plane) (radius b a ε p)) := by
  have hu' : ContinuousOn u (Ici 0) := fun t ht => (hu.2 t ht).continuousWithinAt
  intro T hT
  exact trapping hc hb hε hT hu.1 (hu'.mono Icc_subset_Ici_self)
    (fun t ht => (hu.2 t ht.1).mono (Ici_subset_Ici.mpr ht.1))

theorem forward {c b a ε : ℝ} (hc : c ≤ 1) (hb : 0 < b) (hε : 0 < ε) (p : Plane) :
    ∃ u, trajectory (field c b a ε) p u := by
  apply Continuation.global (field_smooth c b a ε) (radius b a ε p)
  intro T hT u hu
  exact trapping hc hb hε hT hu.1 (fun t ht => (hu.2 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu.2 t (Ico_subset_Icc_self ht)).hasDerivWithinAt)

end Planar
end KineticCanards
