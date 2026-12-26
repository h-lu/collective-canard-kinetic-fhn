module
public import Solution.LegFall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The reference radius and the two small scales, with no chosen limiting aspect ratio. -/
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

def count (R r : ι → ℝ) (i : ι) := span (r i) (R i)
def line (l : Filter ι) := across l fun _ => seg
def openLine (l : Filter ι) := across l fun _ => piece

structure Zoom (l : Filter ι) (R r h : ι → ℝ) : Prop where
  limit : Tendsto h l (𝓝 0)
  small : ∀ᶠ i in l, 0 < r i ∧ √(r i) ≤ h i
  radius : ∀ᶠ i in l, R i ∈ Ioc 0 2 ∧ r i ≤ (R i)^3

namespace Zoom
variable (S : Zoom l R r h)
include S

theorem comp {p : κ → ι} (hp : Tendsto p k l) :
    Zoom k (R ∘ p) (r ∘ p) (h ∘ p) :=
  ⟨S.limit.comp hp,hp.eventually S.small,hp.eventually S.radius⟩

theorem rp : ∀ᶠ i in l, 0 < r i := S.small.mono fun _ hi => hi.1
theorem hp : ∀ᶠ i in l, 0 < h i := S.small.mono fun _ hi => (sqrt_pos.mpr hi.1).trans_le hi.2
theorem pos : ∀ᶠ i in l, 0 < R i := S.radius.mono fun _ hi => hi.1.1
theorem nonneg : ∀ᶠ i in l, 0 ≤ R i := S.pos.mono fun _ hi => hi.le
theorem hnn : ∀ᶠ i in l, 0 ≤ h i := S.hp.mono fun _ hi => hi.le
theorem rnn : ∀ᶠ i in l, 0 ≤ r i := S.rp.mono fun _ hi => hi.le
theorem np : ∀ᶠ i in l, 0 < count R r i :=
  (S.pos.and S.rp).mono fun _ hi => sq_pos_of_pos (div_pos hi.1 hi.2)

theorem hsmall : ∀ᶠ i in l, h i ≤ 1 := S.limit.eventually (ge_mem_nhds zero_lt_one)
theorem le : ∀ᶠ i in l, r i ≤ h i := by
  filter_upwards [S.small,S.hsmall] with i hi hs
  linarith [sq_sqrt hi.1.le,
    pow_le_one₀ ((sqrt_nonneg _).trans hi.2) hs (n := 2),
    show h i^2 ≤ h i by nlinarith [(sqrt_nonneg _).trans hi.2],
    pow_le_pow_left₀ (sqrt_nonneg _) hi.2 2]

theorem vanishes : Tendsto r l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds S.limit S.rnn S.le

theorem bounded : R =O[l] fun _ => (1:ℝ) := IsBigO.by_const
  (C := 2) (S.radius.mono fun _ hi => (abs_of_pos hi.1.1).trans_le hi.1.2)

theorem rb : r =O[l] fun _ => (1:ℝ) := IsBigO.by_const
  (C := 1) ((S.rp.and (S.le.and S.hsmall)).mono fun _ hi =>
    (abs_of_pos hi.1).trans_le (hi.2.1.trans hi.2.2))

theorem inv_size : ∀ᶠ i in l, 1/count R r i ≤ r i := by
  filter_upwards [S.small,S.hsmall,S.radius,S.le,S.np] with i hr hh hu he hn
  have hs : r i ≤ R i^2 := by
    rcases le_total (R i) 1 with hb|hb
    · exact hu.2.trans (pow_le_pow_of_le_one hu.1.1.le hb (by decide))
    · exact (he.trans hh).trans (one_le_pow₀ hb)
  rw [div_le_iff₀ hn,count,span,div_pow]
  have := hr.1
  field_simp
  exact hs

theorem height : ∀ᶠ i in l, 1 ≤ h i*count R r i := by
  filter_upwards [S.inv_size,S.le,S.np] with i hu hh hn
  exact (div_le_iff₀ hn).mp (hu.trans hh)

theorem scale : ∀ᶠ i in l, r i*√(count R r i) = R i := by
  filter_upwards [S.rp,S.pos] with i hr hp
  rw [count,span,sqrt_sq (by positivity),mul_div_cancel₀ _ hr.ne']

theorem long : Tendsto (count R r) l atTop := by
  have hh := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨S.vanishes,S.rp⟩ : Tendsto r l (𝓝[>] 0))
  apply tendsto_atTop_mono' l _ hh
  filter_upwards [S.inv_size,S.np,S.rp] with i hi hn hr
  simpa [one_div] using (one_div_le_one_div_of_le (by positivity) hi)

theorem mass_grows : Tendsto (fun i => count R r i*R i) l atTop := by
  have hh := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨S.vanishes,S.rp⟩ : Tendsto r l (𝓝[>] 0))
  apply tendsto_atTop_mono' l _ hh
  filter_upwards [S.rp,S.radius] with i hr hR
  change (r i)⁻¹ ≤ (R i/r i)^2*R i
  field_simp
  exact hR.2

theorem thick : ∀ᶠ i in l, 1 ≤ r i^4*(count R r i)^4 := by
  filter_upwards [S.inv_size,S.np] with i hi hn
  rw [← mul_pow]
  exact one_le_pow₀ ((div_le_iff₀ hn).mp hi)

end Zoom
end KineticCanards.Passage
