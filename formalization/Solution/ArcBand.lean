module
public import Solution.ArcProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conversion of tracking on the rise into a band on each shorter
time interval. The constants below are independent of the actual D. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards
open Gibbs Rise

theorem exponent_of_duration {T : ℝ → ℝ} {γ L : ℝ} (hg : 0 < γ) (hl : 0 < L)
    (ht : Tendsto (fun ε => ε*T ε) (𝓝[>] 0) (𝓝 L)) :
    ∃ c > 0, ∀ᶠ ε in 𝓝[>] 0, exp (c/ε) ≤ ε*exp (γ/2*T ε) := by
  let c := γ/2*L/2
  have hc : 0 < c := by unfold c; positivity
  have hh := ((ht.const_mul (γ/2)).sub (log_error_limit 1)).eventually
    (lt_mem_nhds (show c < γ/2*L-0 by unfold c; linarith [mul_pos hg hl]))
  refine ⟨c,hc,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with ε he hε
  have hp : 0 < ε := hε
  calc
    exp (c/ε) ≤ exp (log ε + γ/2*T ε) := by
      rw [exp_le_exp,div_le_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs (log ε)) hp.le]
    _ = _ := by rw [exp_add,exp_log hp]

namespace Family

def windowError (γ B L : ℝ) := B + 2*((2*B+L)/γ) + 2*(2*B+L)

variable {K b Rm a ε R u v γ C d : ℝ} {A : Family} {hK : 128 ≤ K}

theorem Segment.band (S : A.Segment hK b Rm a ε R u v γ C d .middle)
    (hε : 0 < ε) (hC : 0 < A.C) (hR : 0 < R)
    (he : windowError γ (C*sqrt (ε*(A.cycle a ε R).D))
      (ε*((1+|b|)*A.C*R)*(1/γ)) ≤ margin K γ) :
    let q := A.cycle a ε R
    Band hK S.cycle.1.1 γ (A.hit a R v ε-A.hit a R u ε) (fun t => q.μ (t+A.hit a R u ε)) := by
  intro q t ht
  let E := A.hit a R u ε
  let T := A.hit a R v ε
  have hmem (r : ℝ) (hr : r ∈ Icc 0 (T-E)) : r+E ∈ Icc E T :=
    ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have ht' := hmem _ ht
  refine ⟨_,_,S.reg ht',?_⟩
  intro s hs hlen
  have hs' := hmem s ⟨hs.1,hs.2.trans ht.2⟩
  have hz₁ := S.passage.z_mem S.cycle hs'
  have hz₂ := S.passage.z_mem S.cycle ht'
  have hx := S.cycle.2.2.2.2.2.2.1.monotoneOn
    (Ioo_subset_Icc_self (S.range hs')) (Ioo_subset_Icc_self (S.range ht'))
    (add_le_add_left hs.2 E)
  have htP := (S.range ht').2.trans S.cycle.2.1.2
  have hy := S.cycle.variation hε S.estimates.2.1 (S.range hs').1.le htP.le
    (add_le_add_left hs.2 E)
  rw [add_sub_add_right_eq_sub] at hy
  have hl := hy.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
  apply le_trans _ he
  apply window_bound (S.profile S.cycle.1.1 _ hs') (S.profile S.cycle.1.1 _ ht')
    (by unfold Cycle.z at hx; linarith) (r := d/6) _ hl
  intro m hm
  apply S.regular
  exact ⟨hz₁.1.trans (sub_le_sub_right hm.1 _),
    (sub_le_sub_right hm.2 _).trans hz₂.2⟩

theorem Segment.execute (S : A.Segment hK b Rm a ε R u v γ C d .middle)
    (H : Rates K b ε γ) (hC : 0 < A.C) (hR : 0 < R)
    (he : windowError γ (C*sqrt (ε*(A.cycle a ε R).D))
      (ε*((1+|b|)*A.C*R)*(1/γ)) ≤ margin K γ)
    (hb : C*sqrt (ε*(A.cycle a ε R).D) ≤ margin K γ)
    (hs : 256/γ*ε ≤ 1)
    (hi : let μ := (A.cycle a ε R).μ (A.hit a R u ε)
          0 < x μ+a-b*y μ)
    (ho : let q := A.cycle a ε R
          let μ := q.μ (A.hit a R v ε)
          256/γ*((3*K+2)*(C*sqrt (ε*q.D))) < x μ+a-b*y μ)
    {c : ℝ} (hexp : exp (c/ε) ≤ ε*exp (γ/2*(A.hit a R v ε - A.hit a R u ε))) :
    (A.cycle a ε R).expansion K b a ε c (A.hit a R u ε) (A.hit a R v ε) := by
  let q := A.cycle a ε R
  let m := x (q.μ (A.hit a R v ε))
  have ht := S.passage.2.1.le
  have hr := S.reg (right_mem_Icc.mpr ht)
  have hp := S.profile S.cycle.1.1 _ (right_mem_Icc.mpr ht)
  have hsens := sensitivity_ge hK S.cycle.1.1 hr
  have hu := abs_sub_le_iff.mp ((sensitivity_bound hK S.cycle.1.1 (m := m) rfl _ _).trans hp)
  have hg := H.positive
  apply S.cycle.expand (hK := hK) (m := m) H (S.range (left_mem_Icc.mpr ht))
    (S.range (right_mem_Icc.mpr ht)) ht (S.band H.slow.1 hC hR he) _ hs hi _ hexp
  · linarith [margin_le hK hg,hu.2]
  · have hk : 0 ≤ 3*K+2 := by linarith
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hk)
      (by positivity : 0 ≤ 256/γ)).trans_lt ho

end Family
end KineticCanards
