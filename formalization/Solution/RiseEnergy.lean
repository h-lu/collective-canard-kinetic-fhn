module
public import Solution.ShiftPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Bounds for a deterministic difference driven by an exponentially
bounded mean input. In the energy the two cross terms cancel. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace KineticCanards.Rise

def wave (g R t : ℝ) := R * exp (g*t)

variable {K b ε h g R C t : ℝ} {S d j : ℝ → ℝ}

theorem wave_pos (hR : 0 < R) (g t : ℝ) : 0 < wave g R t := mul_pos hR (exp_pos _)
@[simp] theorem wave_zero (g R : ℝ) : wave g R 0 = R := by simp [wave]

theorem wave_deriv (g R t : ℝ) : HasDerivAt (wave g R) (g*wave g R t) t := by
  convert! (((hasDerivAt_id' t).const_mul g).exp).const_mul R using 1
  unfold wave
  ring

theorem wave_mono (hg : 0 < g) (hR : 0 < R) : Monotone (wave g R) :=
  monotone_of_deriv_nonneg (fun s => (wave_deriv _ _ s).differentiableAt)
    (fun s => (wave_deriv _ _ s).deriv.symm ▸ (mul_pos hg (wave_pos hR g s)).le)

theorem wave_le {s : ℝ} (hg : 0 < g) (hR : 0 < R) (hst : s ≤ t) :
    wave g R s ≤ wave g R t := wave_mono hg hR hst

theorem wave_ratio (g R s t : ℝ) : wave g R s * exp (g*(t-s)) = wave g R t := by
  rw [wave,wave,mul_assoc,← exp_add]
  ring_nf

theorem Gap.energy_deriv (H : Gap K b ε h S d j) (hK : 128 ≤ K) (hb : 0 ≤ b)
    (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) :
    ∃ A ≤ K^2*(S r)^2, HasDerivWithinAt (fun t => (d t)^2 + (j t)^2/ε) A (Ici r) r := by
  obtain ⟨L,hL,hd⟩ := H.eq r hr
  refine ⟨_,?_,(hd.pow 2).add (((H.eqY r hr).pow 2).div_const ε)⟩
  norm_num
  rw [show 2*j r*(ε*(d r-b*j r))/ε = 2*j r*(d r-b*j r) by field_simp]
  linarith [sq_nonneg (K*S r - d r), mul_nonneg (show 0 ≤ L-1 by linarith) (sq_nonneg (d r)),
    mul_nonneg hb (sq_nonneg (j r)),sq_nonneg (d r)]

theorem Gap.energy (H : Gap K b ε h S d j) (hK : 128 ≤ K) (hb : 0 ≤ b)
    (hε : 0 < ε) (hR : 0 < R) (hC : K^2 < 2*g*C)
    (hh : h^2 ≤ C*R^2) (ht : 0 ≤ t)
    (hs : ∀ r ∈ Icc 0 t, |S r| ≤ wave g R r) :
    (d t)^2 + (j t)^2/ε ≤ C*(wave g R t)^2 := by
  let A := fun r => C*(wave g R r)^2
  have ha (r : ℝ) : HasDerivAt A (2*g*C*(wave g R r)^2) r := by
    convert! ((wave_deriv g R r).pow 2).const_mul C using 1
    norm_num
    ring
  choose! B hB hB' using fun r hr => H.energy_deriv hK hb hε (r := r) hr
  have hc := ((H.cont.pow 2).add ((H.contY.pow 2).div_const ε)).continuousOn (s := Icc 0 t)
  apply image_le_of_deriv_right_lt_deriv_boundary hc (f' := B) (fun r hr => hB' r hr.1)
    (by simpa [A,H.init,H.initY] using hh) ha _ (right_mem_Icc.mpr ht)
  intro r hr _
  have hi := sq_le_sq.mpr ((hs r (Ico_subset_Icc_self hr)).trans (le_abs_self _))
  exact ((hB r hr.1).trans (mul_le_mul_of_nonneg_left hi
    (sq_nonneg K))).trans_lt (mul_lt_mul_of_pos_right hC (sq_pos_of_pos (wave_pos hR _ _)))

theorem Gap.energy_y (H : Gap K b ε h S d j) (hK : 128 ≤ K) (hb : 0 ≤ b)
    (hε : 0 < ε) (hR : 0 < R) (hC : K^2 < 2*g*C)
    (hh : h^2 ≤ C*R^2) (hc : ε*C ≤ 1) (ht : 0 ≤ t)
    (hs : ∀ r ∈ Icc 0 t, |S r| ≤ wave g R r) : |j t| ≤ wave g R t := by
  have he := H.energy hK hb hε hR hC hh ht hs
  have hj := (div_le_iff₀ hε).mp (show (j t)^2/ε ≤ C*(wave g R t)^2 by
    linarith [sq_nonneg (d t)])
  apply le_of_sq_le_sq _ (wave_pos hR _ _).le
  rw [sq_abs]
  linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (wave g R t))]

end KineticCanards.Rise
