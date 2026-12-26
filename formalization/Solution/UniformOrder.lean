module
public import Solution.SeamPerturbation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform estimates with constants shared over whole pieces and histories. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {f g d u v w z : ι → ℝ}

namespace Asymptotics.IsBigO

theorem positive_bound (h : f =O[l] w) (hw : ∀ᶠ i in l, 0 ≤ w i) :
    ∃ C > 0, ∀ᶠ i in l, |f i| ≤ C*w i := by
  obtain ⟨C,hc,hh⟩ := h.exists_pos
  refine ⟨C,hc,?_⟩
  filter_upwards [hh.bound,hw] with i hi hp
  simpa only [Real.norm_eq_abs,abs_of_nonneg hp] using hi

theorem fixed_bound (h : f =O[l] fun _ => (1:ℝ)) : ∃ C > 0, ∀ᶠ i in l, |f i| ≤ C := by
  simpa using h.positive_bound (Eventually.of_forall fun _ => zero_le_one)

theorem by_le {C : ℝ} (hc : 0 ≤ C) (h : ∀ᶠ i in l, |f i| ≤ C*w i) : f =O[l] w := by
  refine isBigO_iff.mpr ⟨C,?_⟩
  filter_upwards [h] with i hi
  exact hi.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc)

theorem by_abs (h : ∀ᶠ i in l, |f i| ≤ w i) : f =O[l] w :=
  by_le zero_le_one (by simpa using h)

theorem by_pos (h : ∀ᶠ i in l, 0 ≤ f i ∧ f i ≤ w i) : f =O[l] w :=
  by_abs (h.mono fun _ hi => (abs_of_nonneg hi.1).trans_le hi.2)

theorem by_const {C : ℝ} (h : ∀ᶠ i in l, |f i| ≤ C) : f =O[l] fun _ => (1:ℝ) :=
  isBigO_iff.mpr ⟨C,by simpa using h⟩

theorem mul_const_order (h : f =O[l] fun _ => (1:ℝ)) (g₀ : g =O[l] w) :
    (fun i => f i*g i) =O[l] w := by simpa using h.mul g₀

theorem right_order (h : f =O[l] w) (g₀ : g =O[l] fun _ => (1:ℝ)) :
    (fun i => f i*g i) =O[l] w := by simpa using h.mul g₀

theorem away (h : (fun _ => (1:ℝ)) =O[l] f) : ∀ᶠ i in l, f i ≠ 0 :=
  h.eq_zero_imp.mono fun _ hh he => one_ne_zero (hh he)

theorem ratio (h : f =O[l] w) (hg : z =O[l] g) (hn : ∀ᶠ i in l, z i ≠ 0) :
    (fun i => f i/g i) =O[l] fun i => w i/z i := by
  simp only [div_eq_mul_inv]
  exact h.mul (hg.inv_rev (hn.mono fun _ hi he => (hi he).elim))

theorem divide (h : (fun i => f i*g i) =O[l] (fun i => w i*g i))
    (hg : ∀ᶠ i in l, g i ≠ 0) : f =O[l] w :=
  (h.ratio (isBigO_refl _ l) hg).congr'
    (hg.mono fun _ h => mul_div_cancel_right₀ _ h)
    (hg.mono fun _ h => mul_div_cancel_right₀ _ h)

theorem pair {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : ι → E} {y : ι → F} (h : x =O[l] w) (g : y =O[l] w) :
    (fun i => (x i,y i)) =O[l] w := by
  obtain ⟨A,ha,hx⟩ := h.exists_pos
  obtain ⟨B,hb,hy⟩ := g.exists_pos
  refine isBigO_iff.mpr ⟨A+B,?_⟩
  filter_upwards [hx.bound,hy.bound] with i hi hj
  rw [Prod.norm_def,add_mul]
  exact max_le (hi.trans (le_add_of_nonneg_right (by positivity)))
    (hj.trans (le_add_of_nonneg_left (by positivity)))

end Asymptotics.IsBigO

namespace KineticCanards

def across (l : Filter ι) (I : ι → Set κ) : Filter (ι × κ) :=
  comap Prod.fst l ⊓ 𝓟 {p | p.2 ∈ I p.1}

theorem across_iff {I : ι → Set κ} {P : ι × κ → Prop} :
    (∀ᶠ p in across l I, P p) ↔ ∀ᶠ i in l, ∀ t ∈ I i, P (i,t) := by
  rw [across,eventually_inf_principal,eventually_comap]
  constructor
  · exact fun h => h.mono fun i hi t ht => hi (i,t) rfl ht
  intro h
  filter_upwards [h] with i hi
  rintro ⟨j,t⟩ rfl ht
  exact hi t ht

theorem across_fst (l : Filter ι) (I : ι → Set κ) : Tendsto Prod.fst (across l I) l :=
  tendsto_comap.mono_left inf_le_left

theorem across_mem (l : Filter ι) (I : ι → Set κ) : ∀ᶠ p in across l I, p.2 ∈ I p.1 :=
  across_iff.mpr (Eventually.of_forall fun _ _ h => h)

theorem across_map {α : Type*} {m : Filter α} {p : α → ι × κ} {I : ι → Set κ}
    (h : Tendsto (fun i => (p i).1) m l) (hm : ∀ᶠ i in m, (p i).2 ∈ I (p i).1) :
    Tendsto p m (across l I) :=
  tendsto_inf.mpr ⟨tendsto_comap_iff.mpr h,tendsto_principal.mpr hm⟩

theorem across_at {I : ι → Set κ} {t : ι → κ} (h : ∀ᶠ i in l, t i ∈ I i) :
    Tendsto (fun i => (i,t i)) l (across l I) := across_map tendsto_id h

end KineticCanards
