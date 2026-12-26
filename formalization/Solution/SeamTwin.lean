module
public import Solution.SeamOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform comparison of the two matched residuals, up to and including the fold. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {f g d u v w z : ι → ℝ}

namespace KineticCanards

namespace Speed.Seam
variable {a b c : ℝ} {N : ι → ℝ} {D E Y Z F G : ι → ℝ → ℝ}

def friction (N : ι → ℝ) (p : ι × ℝ) := drag (N p.1) p.2

namespace Family
variable (S : Family l a c N D)
include S

theorem multiply (hd : ∀ᶠ i in l, 0 ≤ d i) (hw : ∀ᶠ i in l, 0 ≤ w i)
    (hh : (fun p => values D p-values E p) =O[Inner l a]
      fun p => friction N p*d p.1)
    (hy : values Z =O[Whole l a] amp a c N w) :
    (fun p => (values D p-values E p)*values Z p) =O[Inner l a]
      weight a c N (fun i => w i*d i) := by
  have hm : Inner l a ≤ Whole l a := by
    apply le_def.mpr
    intro s hs
    exact across_iff.mpr ((across_iff.mp hs).mono fun _ hi _ ht => hi _ (Ioo_subset_Icc_self ht))
  refine (hh.mul (hy.mono hm)).trans (IsBigO.by_pos (across_iff.mpr ?_))
  filter_upwards [hd,hw,S.windows] with i hi hv hs
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have := hs.size_pos ht'
  have := hs.dr ht'
  simp only [friction,amp,weight]
  exact ⟨by positivity,by linarith only [mul_le_mul_of_nonneg_left (hs.skew ht') (mul_nonneg hv hi)]⟩

theorem twin (U : Family l a c N E) (hab : a < b)
    (hd : ∀ᶠ i in l, 0 ≤ d i) (hw : ∀ᶠ i in l, 0 ≤ w i)
    (hh : (fun p => values D p-values E p) =O[Inner l a] fun p => friction N p*d p.1)
    (hf : ∀ᶠ i in l, Equation a (D i) (Y i) (F i))
    (hg : ∀ᶠ i in l, Equation a (E i) (Z i) (G i))
    (hi : Twin l d (fun i => Y i a) (fun i => Z i a) (fun i => w i*(N i)^4))
    (h : Twin (Inner l a) (fun p => d p.1) (values F) (values G) (width N w)) :
    Twin (Whole l b) (fun p => d p.1) (values Y) (values Z) (fun p => w p.1) := by
  have h₁ := S.single hw hf hi.fst (h.fst.trans (S.lift_force hw))
  have h₂ := U.single hw hg hi.snd (h.snd.trans (U.lift_force hw))
  refine ⟨S.cap hab hw h₁,U.cap hab hw h₂,?_⟩
  have hp := (hw.and hd).mono (fun i hi => mul_nonneg hi.1 hi.2)
  let R (i : ι) (t : ℝ) := (F i t-G i t)-(D i t-E i t)*Z i t
  have he : ∀ᶠ i in l, Equation a (D i) (Y i-Z i) (R i) := by
    filter_upwards [hf,hg] with i hY hZ
    refine ⟨hY.1.sub hZ.1,fun z hz => ?_⟩
    convert! (hY.2 z hz).sub (hZ.2 z hz) using 1
    rw [Pi.sub_apply]
    unfold R
    ring
  have hi' := hi.diff.congr (fun _ => rfl) (fun i => mul_right_comm _ _ _)
  have hr : (fun p => values F p-values G p) =O[Inner l a] width N (fun i => w i*d i) :=
    h.diff.congr (fun _ => rfl) (fun i => mul_right_comm _ _ _)
  have hv : values R =O[Inner l a] weight a c N (fun i => w i*d i) :=
    (hr.trans (S.lift_force hp)).sub (S.multiply hd hw hh h₂)
  exact S.cap hab hp (S.single hp he hi' hv)

end Family

theorem terminal {b : ℝ} (hb : b ≤ 1)
    (h : Twin (Whole l b) (fun p => d p.1) (values Y) (values Z) (fun p => w p.1)) :
    Twin l d (fun i => Y i 1) (fun i => Z i 1) w :=
  h.comp (across_at (Eventually.of_forall fun _ => right_mem_Icc.mpr hb))

end Speed.Seam
end KineticCanards
