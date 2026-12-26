module
public import Solution.RisePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Stability in the velocity norm with its full square-root weight. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L R κ : ℝ}

namespace Rise
variable {Y Z : ℝ → ℝ} (P : Rise L R N κ)

variable (Q : Rise L R N κ) {δ : ℝ}

def total (L : ℝ) := 3*exp (16*L^2)*cap L
def sqLip (L : ℝ) := total L+18*L^2
def lip (L : ℝ) := 8*L*sqLip L

theorem total_pos (T : P.Tame) : 0 < total L := by
  have := P.cap_pos T
  unfold total
  positivity

theorem sqLip_pos (T : P.Tame) : 0 < sqLip L :=
  add_pos_of_pos_of_nonneg (P.total_pos T) (by positivity)

theorem lip_pos (T : P.Tame) : 0 < lip L := by
  have := P.scales.lp
  have := P.sqLip_pos T
  unfold lip
  positivity

theorem eqn (h : P.Solution Y) (ht : t ∈ seg) :
    HasDerivAt Y (P.rhs t (speed Y t)) t := by
  rw [← P.lin]
  exact h.deriv t ht

theorem difference (T : P.Tame) (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) (ht : t ∈ seg) : |Y t-Z t| ≤ total L*δ := by
  have hp := P.cap_pos T
  have hd := H.nn
  have hn := mul_nonneg hp.le hd
  have hh := T.window.forced (h.cont.sub g.cont) hn hn
    (show 0 ≤ 16*L^2 by positivity) (by simp only [Pi.sub_apply,h.zero,g.zero,sub_zero,abs_zero]; exact add_nonneg hn hn) (fun z hz => by
    have hz' := Ioo_subset_Icc_self hz
    have hz'' := Ioo_subset_Ioc_self hz
    refine ⟨_,_,(P.eqn h hz').sub (Q.eqn g hz'),P.pd_lower Q T h g hz'',
      (P.pair_bound Q T h g H hz'').trans ?_⟩
    have hc := T.window.cp
    rw [← mul_add,← mul_assoc,← mul_assoc,
      show strength L/16 * cap L = 8*L^2 by unfold cap reserve; field_simp]
    have h₀ := add_nonneg (T.window.source_pos hz').le (T.window.drag_nonneg hz')
    linarith only [mul_nonneg (mul_nonneg (sq_nonneg L) hd) h₀]) ht
  unfold total
  change |Y t-Z t| ≤ _ at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (T.window.error_le ht)
    (mul_nonneg (exp_pos (16*L^2)).le hn)]

theorem early (T : P.Tame) (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) (ht : t ∈ seg) (he : t ≤ 1/N) :
    |Y t-Z t| ≤ 18*L^2*δ*N*t := by
  have hh : Icc (0:ℝ) t ⊆ seg := Icc_subset_Icc_right ht.2
  have hd := H.nn
  have hn := P.scales.np
  apply abs_compare ((h.cont.sub g.cont).mono hh) (G := fun z => 18*L^2*δ*N*z)
    (by fun_prop) (by simp [h.zero,g.zero]) _ (right_mem_Icc.mpr ht.1)
  intro z hz i hi hi'
  have hz' := hh (Ioo_subset_Icc_self hz)
  have hz'' : z ∈ piece := ⟨hz.1,hz'.2⟩
  refine ⟨_,_,(P.eqn h hz').sub (Q.eqn g hz'),hasDerivAt_const_mul _,?_⟩
  have hv : 0 ≤ P.pairDamp Y Z z :=
    div_nonneg ((div_nonneg (P.X_nonneg hz') two_pos.le).trans (P.pd_early T hz' (hz.2.le.trans he))) (add_pos (h.speed_pos hz'') (g.speed_pos hz'')).le
  have hu := le_trans (show (0:ℝ) ≤ 18*L^2*δ*N*z by have := hz.1; positivity) hi'.le
  have hb : source κ N R z+drag N z ≤ 3*N := by
    unfold source drag
    linarith only [mul_le_mul_of_nonneg_left (P.scales.layer_bounds hz').2 hn.le,
      P.scales.long,T.radius,mul_pos hn hz.1]
  have hl := (le_abs_self (i*(P.rhs z (speed Y z)-Q.rhs z (speed Z z)+
    P.pairDamp Y Z z*(Y z-Z z))))
  rw [abs_mul,hi,one_mul] at hl
  simp only [Pi.sub_apply] at hu
  replace hl := hl.trans (P.pair_bound Q T h g H hz'')
  linarith only [hl,mul_nonneg hv hu,
    mul_le_mul_of_nonneg_left hb (show 0 ≤ 6*L^2*δ by positivity)]

theorem weighted (T : P.Tame) (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) (ht : t ∈ seg) :
    |Y t-Z t| ≤ sqLip L*δ*shape N t := by
  have hp := P.total_pos T
  have hd := H.nn
  have hn := P.scales.np
  unfold shape sqLip
  rcases le_total (N*t) 1 with he|he
  · rw [min_eq_right he]
    have hi : t ≤ 1/N := (le_div_iff₀ hn).mpr (by rwa [mul_comm])
    linarith only [P.early Q T h g H ht hi,
      mul_nonneg (mul_nonneg hp.le hd) (mul_nonneg hn.le ht.1)]
  · rw [min_eq_left he,mul_one]
    linarith only [P.difference Q T h g H ht,mul_nonneg (sq_nonneg L) hd]

theorem vary (T : P.Tame) (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) (ht : t ∈ seg) :
    |speed Y t-speed Z t| ≤ lip L*δ*size N t := by
  have hl := P.scales.lp
  have hd := H.nn
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,h.speed_zero,g.speed_zero,sub_zero,abs_zero]
    exact mul_nonneg (mul_nonneg (P.lip_pos T).le hd) (sqrt_nonneg _)
  have hs : 0 < size N t := sqrt_pos.mpr (lt_min zero_lt_one (mul_pos P.scales.np he))
  have hb := P.weighted Q T h g H ht
  have hp := add_pos (h.speed_pos ⟨he,ht.2⟩) (g.speed_pos ⟨he,ht.2⟩)
  have hh : size N t ≤ 8*L*(speed Y t+speed Z t) := by
    have hy := (P.speed_bounds h ht).1
    rw [one_div,inv_mul_le_iff₀ (by positivity)] at hy
    linarith [mul_nonneg hl.le (g.speed_pos ⟨he,ht.2⟩).le]
  rw [← h.speed_sq ht,← g.speed_sq ht,sq_sub_sq,abs_mul,abs_of_pos hp] at hb
  have ht' : size N t^2 = shape N t := sq_sqrt (le_min zero_le_one
    (mul_nonneg P.scales.np.le ht.1))
  apply le_of_mul_le_mul_left _ hs
  unfold lip
  rw [← ht'] at hb
  linarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (speed Y t-speed Z t)),
    mul_le_mul_of_nonneg_left hb hl.le]

theorem vary_le (T : P.Tame) (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) (ht : t ∈ seg) :
    |speed Y t-speed Z t| ≤ lip L*δ :=
  (P.vary Q T h g H ht).trans (mul_le_of_le_one_right
    (mul_nonneg (P.lip_pos T).le H.nn) (sqrt_le_one.mpr (min_le_left _ _)))

end Rise
end KineticCanards.Speed
