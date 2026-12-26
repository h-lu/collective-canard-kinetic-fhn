module
public import Solution.PassageScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform smallness of the turn, fold and acceleration scales. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)

variable {K b Rm L A s a : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {R r h d q w : ι → ℝ} {X Y : ι → Leg}

namespace Zoom
variable (S : Zoom l R r h)
include S

theorem scales (hl : 4 ≤ L) : ∀ᶠ i in l, Scales L (R i) (count R r i) (relax L) := by
  have hp : 0 < L := by linarith
  have hm : 0 < margin L := by unfold margin; positivity
  have hk : 0 < relax L := by unfold relax strength; positivity
  have h₁ : ∀ᶠ i in l, 32*L^2*r i ≤ margin L :=
    (S.vanishes.const_mul _).eventually (ge_mem_nhds (by simpa using hm))
  filter_upwards [S.pos,S.long.eventually (eventually_ge_atTop 4),S.np,S.scale,h₁,
    S.mass_grows.eventually (eventually_ge_atTop (4/(relax L)^2))] with i hi hn hn' hs hu hb
  refine ⟨by linarith,hi,hn,hk,?_,?_⟩
  · rw [gain,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu (sqrt_nonneg (count R r i)),
      congrArg (fun x => 32*L^2*x) hs]
  · rw [div_le_iff₀ (by positivity)] at hb
    linarith only [hb]

theorem windows (ha : a ∈ Ico (0:ℝ) 1) {c : ℝ} (hc : c ∈ Ioc 0 1) :
    ∀ᶠ i in l, Seam.Window a c (count R r i) := by
  have hu := sub_pos.mpr ha.2
  filter_upwards [S.long.eventually (eventually_ge_atTop 1),
    S.long.eventually (eventually_ge_atTop ((1/(1-a))^2))] with i hi hh
  refine ⟨ha.1,ha.2,hc.1,hc.2,hi,?_⟩
  have hx := sqrt_le_sqrt hh
  rw [sqrt_sq (by positivity),div_le_iff₀ hu] at hx
  rw [div_le_iff₀ (sqrt_pos.mpr (zero_lt_one.trans_le hi)),mul_comm]
  exact hx

theorem range_ready (hl : 4 ≤ L) :
    ∀ᶠ i in l, (∀ σ e s bias J, |s| = 1 → |bias| ≤ (1:ℝ) →
      (∀ t ∈ seg, Profile P L σ (e/R i) (s*e*(1-t))) → e ≤ 2 → ContinuousOn J seg →
      Leg.Range P L (R i) (r i) (h i) ⟨σ,e,s,bias,J⟩) := by
  have hp : 0 < L := by linarith
  have hm : 0 < margin L := by unfold margin; positivity
  have hw : 0 < Speed.weak L := by unfold Speed.weak; positivity
  have h₁ : ∀ᶠ i in l, 2*L*h i ≤ margin L :=
    (S.limit.const_mul _).eventually (ge_mem_nhds (by simpa using hm))
  have h₂ : ∀ᶠ i in l, 16*L^5*h i ≤ Speed.weak L :=
    (S.limit.const_mul _).eventually (ge_mem_nhds (by simpa using hw))
  filter_upwards [S.scales hl,S.rp,S.radius,h₂,S.height,h₁,S.hsmall] with i hs hr he hw' ht hm' hh
  exact fun _ _ _ _ _ hsg hb hP hE hJ =>
    ⟨hs,hr,he.1.2,hsg,hb,hP,hE,hJ,hw',ht,hm',hh⟩

theorem relative : r =O[l] R := by
  refine IsBigO.by_pos ?_
  filter_upwards [S.rp,S.scale,S.long.eventually (eventually_ge_atTop 1)] with i hr he hn
  exact ⟨hr.le,(le_mul_of_one_le_right hr.le (one_le_sqrt.mpr hn)).trans_eq he⟩

theorem hrel : r =O[l] h := IsBigO.by_pos (S.rnn.and S.le)
theorem hb : h =O[l] fun _ => (1:ℝ) := IsBigO.by_pos (S.hnn.and S.hsmall)

theorem r_load : (fun _ => (1:ℝ)) =O[l] (fun i => r i*h i*(count R r i)^4) := by
  refine IsBigO.by_pos ?_
  filter_upwards [S.thick,S.rp,S.le,S.hsmall] with i he hr hl hh
  refine ⟨zero_le_one,he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  rw [show (4:ℕ)=1+3 from rfl,pow_add,pow_one]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_of_le_one hr.le (hl.trans hh) (by decide : (3:ℕ) ≠ 0)).trans hl) hr.le

end Zoom
end KineticCanards.Passage
