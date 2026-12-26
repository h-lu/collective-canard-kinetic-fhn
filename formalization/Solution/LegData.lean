module
public import Solution.PassageProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Physical data, signed voltage, and the two normalized squared-speed equations. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)
variable {K b Rm σ R L N r A s t e h : ℝ}
variable (P : Physical K b Rm)

theorem profiles (hA : 1 ≤ A) :
    ∃ L ≥ 4, ∀ᶠ σ in 𝓝 (0:ℝ), ∀ e ∈ Icc (1/A) A, ∀ z ∈ Icc (-1:ℝ) Rm,
      Profile P L σ e z := by
  let S := Icc (-1:ℝ) 1 ×ˢ Icc (1/A) A ×ˢ Icc (-1:ℝ) Rm
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have ha : 0 < A := by linarith
  have hn (p : ℝ × ℝ × ℝ) (hp : p ∈ S) : 0 < p.2.1 :=
    (one_div_pos.mpr ha).trans_le hp.2.1.1
  have hc : ContinuousOn (bound P) S := by
    have hu := P.a_smooth.continuous
    have hv := (P.b_smooth b).continuous
    have hw := (right_smooth (P.b_smooth b)).continuous
    unfold bound
    dsimp only
    fun_prop (disch := (intro p hp; try (have := hn p hp; have := P.a_pos (p.1,p.2.2); have := P.b_pos b (p.1,p.2.2); positivity)))
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨max 4 C,le_max_left _ _,?_⟩
  filter_upwards [sharp_bounds P,Icc_mem_nhds (by norm_num : (-1:ℝ)<0) zero_lt_one] with σ h hσ
  intro e he z hz
  have hp : (σ,e,z) ∈ S := ⟨hσ,he,hz⟩
  exact profile_bound P (hn _ hp) (h z hz).1 (h z hz).2
    ((le_abs_self _).trans ((hC _ hp).trans (le_max_right _ _)))

def span (r R : ℝ) := (R/r)^2
def relax (L : ℝ) := strength L/32
def tolerance (L h : ℝ) := 16*L^5*h

structure Leg where
  σ : ℝ
  E : ℝ
  s : ℝ
  bias : ℝ
  J : ℝ → ℝ

namespace Leg
variable (X : Leg)
def z (t : ℝ) := X.s*X.E*(1-t)
def atPos (t : ℝ) := (X.σ,X.z t)
def n (r : ℝ) := span r X.E
def stiff (r t : ℝ) := 2*X.n r*(1-t)*P.a (X.atPos t)
def ref (t : ℝ) := P.B b (X.atPos t)
def baseTerm (r t : ℝ) := X.stiff P r t*X.ref P t
def drive (t : ℝ) := -2*X.s*X.E*(X.bias+X.J t)
def linear (b : ℝ) (_t : ℝ) := 2*X.s*X.E*b
def riseA (r t : ℝ) := X.baseTerm P r t+X.drive t
def riseB (r t : ℝ) := X.linear b t-X.stiff P r t
def fallB (r t : ℝ) := X.stiff P r t+(-X.linear b t)

open scoped Classical in
def pick (A B : ℝ → ℝ) :=
  if h : ∃ Y, Turn A B Y then h.choose else fun _ => 0
theorem pick_spec {A B : ℝ → ℝ} (he : ∃ Y, Turn A B Y) : Turn A B (pick A B) := by
  unfold pick
  rw [dite_eq_left he]
  exact he.choose_spec

def rising (r : ℝ) := pick (X.riseA P r) (X.riseB P r)
def falling (r : ℝ) := pick (X.riseA P r) (X.fallB P r)
def up (r : ℝ) := speed (X.rising P r)
def down (r : ℝ) := speed (X.falling P r)
def predicted (r t : ℝ) := (P.F (X.atPos 0)^2-P.F (X.atPos t)^2)/r^2

theorem z_deriv (t : ℝ) : HasDerivAt X.z (-(X.s*X.E)) t := by
  simpa only [mul_neg,mul_one] using! ((hasDerivAt_id' t).const_sub 1).const_mul (X.s*X.E)

theorem pos_cont : Continuous X.atPos := by unfold atPos z; fun_prop
theorem stiff_cont (r : ℝ) : Continuous (X.stiff P r) :=
  (show Continuous (fun t => 2*X.n r*(1-t)) by fun_prop).mul
    (P.a_smooth.continuous.comp X.pos_cont)
theorem ref_cont : Continuous (X.ref P) := (P.b_smooth b).continuous.comp X.pos_cont
theorem ref_deriv (t : ℝ) :
    HasDerivAt (X.ref P) (right (P.B b) (X.atPos t)*(-(X.s*X.E))) t :=
  (right_deriv (P.b_smooth b) X.σ _).comp t (X.z_deriv t)

theorem deriv_sq (t : ℝ) : HasDerivAt (fun t => X.ref P t^2)
    (-X.s*(2*X.E*X.ref P t*right (P.B b) (X.atPos t))) t := by
  convert! (X.ref_deriv P t).pow 2 using 1
  norm_num
  ring

end Leg
end KineticCanards.Passage
