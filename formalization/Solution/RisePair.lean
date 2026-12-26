module
public import Solution.RiseDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Comparison equations for two rising pieces with common turn and fold scales. -/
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

structure Nearby (δ : ℝ) : Prop where
  nn : 0 ≤ δ
  x : ∀ t ∈ seg, |P.X t-Q.X t| ≤ L*δ*drag N t
  target : ∀ t ∈ seg, |P.B t-Q.B t| ≤ L*δ
  slope : ∀ t ∈ seg,
    |deriv (fun z => P.B z^2) t-deriv (fun z => Q.B z^2) t| ≤ L*δ*R
  forcing : ∀ t ∈ seg, ∀ v ∈ Icc 0 (3*L),
    |(P.F t+P.G t*v)-(Q.F t+Q.G t*v)| ≤ L*δ*source κ N R t

def pairDamp (Y Z : ℝ → ℝ) (t : ℝ) := (P.X t-P.G t)/(speed Y t+speed Z t)

theorem pd_early (T : P.Tame) (ht : t ∈ seg) (he : t ≤ 1/N) :
    P.X t/2 ≤ P.X t - P.G t := by
  have h := P.scales
  have hl := h.lp
  have hn := h.np
  have ht' := (le_div_iff₀ hn).mp he
  have hx := (div_le_iff₀ hl).mp (P.x t ht).1
  have hg := h.g_le.trans ((mul_le_of_le_one_left (sqrt_nonneg _) h.mg_le).trans h.sq)
  have hd := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (T.linear t ht)) hl.le
  unfold gain at hg
  apply le_of_mul_le_mul_right _ hl
  linarith only [h.long,hg,hx,ht',hd]

theorem pd_lower (T : P.Tame) (h : P.Solution Y) (g : Q.Solution Z) (ht : t ∈ piece) :
    strength L*drag N t ≤ P.pairDamp Y Z t+16*L^2 := by
  have ht' := Ioc_subset_Icc_self ht
  have hl := P.scales.lp
  have hp := add_pos (h.speed_pos ht) (g.speed_pos ht)
  have hv : speed Y t+speed Z t ≤ 6*L := by
    linarith [(P.speed_range h ht').2,(Q.speed_range g ht').2]
  have hh : strength L*drag N t*(speed Y t+speed Z t) ≤ P.X t/2 := by
    have hd := T.window.drag_nonneg ht'
    refine (mul_le_mul_of_nonneg_left hv (show 0 ≤ strength L*drag N t by
      unfold strength; positivity)).trans ?_
    rw [show strength L*drag N t*(6*L) = N*(1-t)/L/2 by unfold strength drag; field_simp; ring]
    gcongr
    exact (P.x t ht').1
  rw [← sub_le_iff_le_add,pairDamp,le_div_iff₀ hp]
  rcases le_total t (1/N) with he|he
  · linarith only [hh,P.pd_early T ht' he,mul_nonneg (sq_nonneg L) hp.le]
  have hb := P.late_speed h ⟨he,ht.2⟩
  have hv' : P.G t ≤ 16*L^2*(speed Y t+speed Z t) := by
    refine ((le_abs_self _).trans (T.linear t ht')).trans ?_
    calc L*R ≤ L*2 := mul_le_mul_of_nonneg_left T.radius hl.le
         _ = 16*L^2*(1/(8*L)) := by field_simp; ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [g.speed_pos ht]) (by positivity)
  linarith only [hh,hv',P.X_nonneg ht']

theorem pair_identity (h : P.Solution Y) (g : Q.Solution Z) (ht : t ∈ piece) :
    P.rhs t (speed Y t) - Q.rhs t (speed Z t) + P.pairDamp Y Z t*(Y t-Z t) =
      (P.X t-Q.X t)*(P.B t-speed Z t) + Q.X t*(P.B t-Q.B t) +
      ((P.F t+P.G t*speed Z t)-(Q.F t+Q.G t*speed Z t)) := by
  have ht' := Ioc_subset_Icc_self ht
  have hp := add_pos (h.speed_pos ht) (g.speed_pos ht)
  rw [← h.speed_sq ht',← g.speed_sq ht',sq_sub_sq, pairDamp,
    ← mul_assoc,div_mul_cancel₀ _ hp.ne']
  unfold rhs
  ring

theorem X_drag (ht : t ∈ seg) : |P.X t| ≤ L*drag N t := by
  rw [abs_of_nonneg (P.X_nonneg ht),drag,← mul_assoc]
  exact (P.x t ht).2

theorem target_abs (ht : t ∈ seg) : |P.B t| ≤ L := by
  rw [abs_of_pos ((one_div_pos.mpr P.scales.lp).trans_le (P.target t ht).1)]
  exact (P.target t ht).2

theorem pair_bound (T : P.Tame) (h : P.Solution Y) (g : Q.Solution Z)
    (H : P.Nearby Q δ) (ht : t ∈ piece) :
    |P.rhs t (speed Y t) - Q.rhs t (speed Z t) + P.pairDamp Y Z t*(Y t-Z t)| ≤
      6*L^2*δ*(source κ N R t+drag N t) := by
  have ht' := Ioc_subset_Icc_self ht
  have hl := P.scales.lp
  have hδ := H.nn
  have hd := T.window.drag_nonneg ht'
  have hv := Q.speed_range g ht'
  have hv' : |P.B t-speed Z t| ≤ 4*L := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hv.1]
    linarith [(P.target_abs ht'),hv.2]
  rw [P.pair_identity Q h g ht]
  apply (abs_add_le _ _).trans
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (b := L*δ*drag N t*(4*L)) (d := L*drag N t*(L*δ)) ?_ ?_))
    (H.forcing t ht' _ hv)).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (H.x t ht') hv' (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul (Q.X_drag ht') (H.target t ht') (abs_nonneg _) (by positivity)
  · linarith only [mul_nonneg (sq_nonneg L) (mul_nonneg hδ hd),
      mul_le_mul_of_nonneg_right (show L ≤ 6*L^2 by nlinarith [P.scales.large])
        (mul_nonneg hδ (T.window.source_pos ht').le)]

end Rise
end KineticCanards.Speed
