module
public import Solution.TwinOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Smooth substitutions and inversion with explicit nondegeneracy hypotheses. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {f g d u v w z : ι → ℝ}

namespace KineticCanards

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {x y x' y' : ι → E}

namespace Twin

theorem inv (h : Twin l d f g w) (hf : w =O[l] f) (hg : w =O[l] g)
    (hn : ∀ᶠ i in l, w i ≠ 0) :
    Twin l d (fun i => (f i)⁻¹) (fun i => (g i)⁻¹) (fun i => (w i)⁻¹) := by
  have h₁ := hf.inv_rev (hn.mono fun _ hi he => (hi he).elim)
  have h₂ := hg.inv_rev (hn.mono fun _ hi he => (hi he).elim)
  refine ⟨h₁,h₂,(h.swap.diff.mul (h₁.mul h₂)).congr' ?_ ?_⟩
  · filter_upwards [hf.eq_zero_imp,hg.eq_zero_imp,hn] with i hp hq hh
    have := mt hp hh
    have := mt hq hh
    field_simp
  filter_upwards [hn] with i hi
  field_simp

theorem div (h : Twin l d f g w) (q : Twin l d u v z) (hu : z =O[l] u) (hv : z =O[l] v)
    (hn : ∀ᶠ i in l, z i ≠ 0) :
    Twin l d (fun i => f i/u i) (fun i => g i/v i) (fun i => w i/z i) := by
  simpa only [div_eq_mul_inv] using h.mul (q.inv hu hv hn)

theorem div_bdd (h : Twin l d f g w) (q : Twin l d u v (fun _ => 1))
    (hu : (fun _ => (1:ℝ)) =O[l] u) (hv : (fun _ => (1:ℝ)) =O[l] v) :
    Twin l d (fun i => f i/u i) (fun i => g i/v i) w := by
  simpa using h.div q hu hv (Eventually.of_forall fun _ => one_ne_zero)

theorem smooth [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ F]
    (h : Twin l d x y (fun _ => 1)) {P : E → F} (hp : ContDiff ℝ ∞ P) :
    Twin l d (fun i => P (x i)) (fun i => P (y i)) (fun _ => 1) := by
  obtain ⟨A,ha,hx⟩ := h.fst.exists_pos
  obtain ⟨B,hb,hy⟩ := h.snd.exists_pos
  let S := Metric.closedBall (0:E) (A+B)
  have hm : ∀ᶠ i in l, x i ∈ S ∧ y i ∈ S := by
    filter_upwards [hx.bound,hy.bound] with i hi hj
    simp only [S,Metric.mem_closedBall,dist_zero_right,norm_one,mul_one] at *
    constructor <;> linarith
  have hs : IsCompact S := isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hp.continuous.continuousOn
  obtain ⟨K,hk⟩ := hp.contDiffOn.exists_lipschitzOnWith (by simp) (convex_closedBall ..) hs
  apply one
  · exact isBigO_iff.mpr ⟨C,hm.mono fun _ hi => by simpa using hC _ hi.1⟩
  · exact isBigO_iff.mpr ⟨C,hm.mono fun _ hi => by simpa using hC _ hi.2⟩
  refine IsBigO.trans (g := fun i => x i-y i) ?_ h.gap
  exact isBigO_iff.mpr ⟨K,hm.mono fun _ hi => hk.norm_sub_le hi.1 hi.2⟩

theorem inside {S : Set E} (hs : IsCompact S) (hx : ∀ᶠ i in l, x i ∈ S)
    (hy : ∀ᶠ i in l, y i ∈ S) (hd : (fun i => x i-y i) =O[l] d) :
    Twin l d x y (fun _ => 1) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (continuousOn_id (α := E))
  exact one (isBigO_iff.mpr ⟨C,hx.mono fun _ hi => by simpa using hC _ hi⟩)
    (isBigO_iff.mpr ⟨C,hy.mono fun _ hi => by simpa using hC _ hi⟩) hd

theorem smooth_away [NormedSpace ℝ E] [ProperSpace E]
    (h : Twin l d x y (fun _ => 1)) {P : E → ℝ} (hp : Continuous P) (hh : ∀ z, 0 < P z) :
    (fun _ => (1:ℝ)) =O[l] (fun i => P (x i)) ∧
    (fun _ => (1:ℝ)) =O[l] (fun i => P (y i)) := by
  obtain ⟨A,ha,hx⟩ := h.fst.exists_pos
  obtain ⟨B,hb,hy⟩ := h.snd.exists_pos
  let S := Metric.closedBall (0:E) (A+B)
  have hm : ∀ᶠ i in l, x i ∈ S ∧ y i ∈ S := by
    filter_upwards [hx.bound,hy.bound] with i hi hj
    simp only [S,Metric.mem_closedBall,dist_zero_right,norm_one,mul_one] at *
    constructor <;> linarith
  obtain ⟨C,hc,hu⟩ := (isCompact_closedBall (0:E) (A+B)).exists_forall_le' hp.continuousOn
    (fun z _ => hh z)
  have he (z : E) (hz : z ∈ S) : |(1:ℝ)| ≤ 1/C*P z := by
    rw [abs_one,one_div,le_inv_mul_iff₀ hc,mul_one]
    exact hu z hz
  exact ⟨IsBigO.by_le (by positivity) (hm.mono fun _ hi => he _ hi.1),
    IsBigO.by_le (by positivity) (hm.mono fun _ hi => he _ hi.2)⟩

end Twin
end KineticCanards
