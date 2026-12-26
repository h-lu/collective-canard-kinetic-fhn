module
public import Solution.ForcedDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform damping estimates and exact equations for deviations from the slow velocity. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

variable {L R κ : ℝ}

def reserve (c A : ℝ) := 16*A/c
def strength (L : ℝ) := 1/(12*L^2)

namespace Damp
variable (S : Damp L R N κ c)
include S

theorem reserve_ge (ha : 0 ≤ a) : a ≤ reserve c a := by
  rw [reserve,le_div_iff₀ S.cp]
  linarith [mul_le_of_le_one_right ha S.cu]

theorem localized {F : ℝ → ℝ} (hf : ContinuousOn F seg) (ha : 0 ≤ a)
    (hi : |F 0| ≤ a) (he : ∀ z ∈ Ioo (0:ℝ) 1, ∃ v d,
      HasDerivAt F v z ∧ c*drag N z ≤ d ∧ |v+d*F z| ≤ a*source κ N R z)
    (ht : t ∈ seg) : |F t| ≤ reserve c a*error κ N R t := by
  have hr := S.reserve_ge ha
  have hh := S.forced hf (ha.trans hr) le_rfl le_rfl (by simpa using hi.trans hr) (fun z hz => by
    obtain ⟨v,d,hv,hd,he⟩ := he z hz
    refine ⟨v,d,hv,by simpa using hd,he.trans_eq ?_⟩
    have := S.cp
    unfold reserve
    rw [zero_mul,add_zero]
    field_simp) ht
  simpa using hh

end Damp

namespace Rise
variable {Y Z : ℝ → ℝ} (P : Rise L R N κ)

structure Tame : Prop where
  scale : 16*κ ≤ strength L
  radius : R ≤ 2
  linear : ∀ t ∈ seg, |P.G t| ≤ L*R
  slope : ∀ t ∈ seg, HasDerivAt (fun u => P.B u^2) (deriv (fun u => P.B u^2) t) t
  bound : ∀ t ∈ seg, |deriv (fun u => P.B u^2) t| ≤ L*R

def dev (Y : ℝ → ℝ) (t : ℝ) := Y t - P.B t^2
def amp (Y : ℝ → ℝ) (t : ℝ) := speed Y t + P.B t
def damp (Y : ℝ → ℝ) (t : ℝ) := P.X t / P.amp Y t
def rem (Y : ℝ → ℝ) (t : ℝ) := P.F t + P.G t*speed Y t - deriv (fun u => P.B u^2) t
def cap (L : ℝ) := reserve (strength L) (8*L^2)

theorem Tame.window {P : Rise L R N κ} (T : P.Tame) : Damp L R N κ (strength L) := by
  have h := P.scales.lp
  refine ⟨P.scales,by unfold strength; positivity,?_,T.scale⟩
  rw [strength,div_le_iff₀ (by positivity)]
  nlinarith [P.scales.large]

theorem amp_range (h : P.Solution Y) (ht : t ∈ seg) : P.amp Y t ∈ Icc (1/L) (4*L) := by
  have hv := P.speed_range h ht
  have hb := P.target t ht
  unfold amp
  constructor <;> linarith [hv.1,hv.2,hb.1,hb.2]

theorem amp_pos (h : P.Solution Y) (ht : t ∈ seg) : 0 < P.amp Y t :=
  (one_div_pos.mpr P.scales.lp).trans_le (P.amp_range h ht).1

theorem amp_cancel (h : P.Solution Y) (ht : t ∈ seg) :
    P.amp Y t * (speed Y t-P.B t) = P.dev Y t := by
  unfold amp dev
  rw [← h.speed_sq ht]
  ring

theorem damp_lower (h : P.Solution Y) (ht : t ∈ seg) :
    strength L * drag N t ≤ P.damp Y t := by
  have hl := P.scales.lp
  have hg : 0 ≤ drag N t := mul_nonneg P.scales.np.le (sub_nonneg.mpr ht.2)
  rw [damp,le_div_iff₀ (P.amp_pos h ht)]
  refine (mul_le_mul_of_nonneg_left ((P.amp_range h ht).2.trans
    (show 4*L ≤ 12*L by linarith)) (show 0 ≤ strength L * drag N t by
      unfold strength; positivity)).trans ?_
  rw [show strength L * drag N t * (12*L) = N*(1-t)/L by unfold strength drag; field_simp]
  exact (P.x _ ht).1

theorem dev_deriv (T : P.Tame) (h : P.Solution Y) (ht : t ∈ seg) :
    HasDerivAt (P.dev Y) (P.rem Y t - P.damp Y t*P.dev Y t) t := by
  have hh := (h.deriv t ht).sub (T.slope t ht)
  rw [P.lin] at hh
  convert! hh using 1
  unfold rem damp rhs
  rw [← P.amp_cancel h ht,← mul_assoc,div_mul_cancel₀ _ (P.amp_pos h ht).ne']
  unfold speed
  ring

theorem cap_pos (T : P.Tame) : 0 < cap L :=
  (show 0 < 8*L^2 by have := P.scales.lp; positivity).trans_le
    (T.window.reserve_ge (by positivity))

theorem dev_bound (T : P.Tame) (h : P.Solution Y) (ht : t ∈ seg) :
    |P.dev Y t| ≤ cap L*error κ N R t := by
  have hl := P.scales.lp
  apply T.window.localized (h.cont.sub (P.cb.pow 2)) (by positivity) _ _ ht
  · change |Y 0 - P.B 0^2| ≤ _
    rw [h.zero,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg _)]
    have hb := P.target 0 (by simp)
    nlinarith [hb.2,(one_div_pos.mpr hl).trans_le hb.1]
  intro z hz
  have hz' := Ioo_subset_Icc_self hz
  refine ⟨_,_,P.dev_deriv T h hz',P.damp_lower h hz',?_⟩
  change |P.rem Y z - P.damp Y z * P.dev Y z + P.damp Y z * P.dev Y z| ≤ _
  rw [sub_add_cancel]
  refine (abs_sub _ _).trans ((add_le_add (P.forcing z hz' _ (P.speed_range h hz'))
    (T.bound z hz')).trans ?_)
  have hh := mul_pos P.scales.np (P.scales.layer_bounds hz').1
  unfold source budget
  linarith only [mul_le_mul_of_nonneg_right (show margin L ≤ 8*L^2 by
    nlinarith [P.scales.large,P.scales.mg_le]) hh.le,
    mul_le_mul_of_nonneg_right (show L ≤ 4*L^2 by nlinarith [P.scales.large]) P.scales.pos.le]

theorem scale_down (h : P.Solution Y) (ht : t ∈ seg) {f : ℝ}
    (hf : |P.amp Y t*f| ≤ x) : |f| ≤ L*x := by
  rw [abs_mul,abs_of_pos (P.amp_pos h ht)] at hf
  have hl := P.scales.lp
  have hh := mul_le_mul_of_nonneg_left (P.amp_range h ht).1 hl.le
  rw [mul_one_div_cancel hl.ne'] at hh
  linarith only [mul_le_mul_of_nonneg_left hf hl.le,
    mul_le_mul_of_nonneg_right hh (abs_nonneg f)]

theorem track (T : P.Tame) (h : P.Solution Y) (ht : t ∈ seg) :
    |speed Y t-P.B t| ≤ L*cap L*error κ N R t := by
  rw [mul_assoc]
  apply P.scale_down h ht
  rw [P.amp_cancel h ht]
  exact P.dev_bound T h ht

end Rise
end KineticCanards.Speed
