module
public import Solution.SeamMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A common coefficient range for both rising and both falling pieces. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Passage
open Variance Speed
open EvenDescent (right right_smooth right_deriv)
variable {K b Rm σ z R L N r A s t e h : ℝ}
variable (P : Physical K b Rm)

theorem trace_a (hz : z ∈ Icc (-1:ℝ) Rm) : P.a (0,z) = 2-z := by
  by_cases h : z = 0
  · simpa [h] using P.a_zero.1
  apply mul_left_cancel₀ h
  rw [← P.factor_tangent,P.j_eq P.strong P.radius.1 hz,j]
  ring

theorem trace_ab (hz : z ∈ Icc (-1:ℝ) Rm) : P.a (0,z)*P.B b (0,z) < 4 := by
  by_cases h : z = 0
  · subst z
    rw [(P.at_fold 0).2,mul_one_div_cancel (P.a_pos _).ne']
    norm_num
  have he : P.a (0,z)*P.B b (0,z) = 1-b*(z-z^2/3) := by
    have ha := P.a_pos (0,z)
    have hi := (P.safe_eq P.strong P.coupling).self_of_nhds z hz
    change P.a (0,z)*(P.safeSpeed b (0,z)/P.a (0,z)) = _
    rw [hi,mul_div_cancel₀ _ ha.ne']
    apply mul_left_cancel₀ h
    rw [P.speed_eq,P.cubic P.strong hz]
    ring
  rw [he]
  have hp : -2 ≤ z-z^2/3 := by nlinarith [hz.1,hz.2,P.radius.2]
  linarith [mul_le_mul_of_nonneg_left hp P.bp.le,P.coupling.2]

theorem sharp_bounds :
    ∀ᶠ σ in 𝓝 (0:ℝ), ∀ z ∈ Icc (-1:ℝ) Rm, P.a (σ,z) ≤ 4 ∧ P.a (σ,z)*P.B b (σ,z) ≤ 4 := by
  have ha := uniform_lt (s := Icc (-1:ℝ) Rm) (p := (0:ℝ)) isCompact_Icc P.a_smooth.continuous
    (continuous_const (y := (4:ℝ))) (by intro z hz; rw [trace_a P hz]; linarith [hz.1])
  have hb := uniform_lt isCompact_Icc (P.a_smooth.mul (P.b_smooth b)).continuous
    continuous_const (fun z hz => trace_ab P hz)
  exact (ha.and hb).mono fun _ hi z hz => ⟨(hi.1 z hz).le,(hi.2 z hz).le⟩

structure Profile (L σ e z : ℝ) : Prop where
  large : 4 ≤ L
  ep : 0 < e
  elo : 1/L ≤ e
  ehi : 4*e ≤ L
  x : 2*e^2*P.a (σ,z) ∈ Icc (1/L) L
  target : P.B b (σ,z) ∈ Icc (1/L) L
  turn : P.a (σ,z) ∈ Icc (4/L) 4
  load : P.a (σ,z)*P.B b (σ,z) ∈ Icc (4/L) 4
  slope : |2*e*P.B b (σ,z)*right (P.B b) (σ,z)| ≤ L

def bound (p : ℝ × ℝ × ℝ) :=
  let q := (p.1,p.2.2)
  let e := p.2.1
  let x := 2*e^2*P.a q
  max 4 (max (1/e) (max (4*e) (max (1/x) (max x (max (1/P.B b q) (max (P.B b q)
    (max (4/P.a q) (max (4/(P.a q*P.B b q)) |2*e*P.B b q*right (P.B b) q|))))))))

theorem profile_bound (he : 0 < e) (ha : P.a (σ,z) ≤ 4)
    (hb : P.a (σ,z)*P.B b (σ,z) ≤ 4) (hL : bound P (σ,e,z) ≤ L) :
    Profile P L σ e z := by
  simp only [bound,max_le_iff] at hL
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hL
  have hl : 0 < L := by linarith
  have hx := P.a_pos (σ,z)
  have hy := P.b_pos b (σ,z)
  have switch {x y : ℝ} (hp : 0 < y) (hh : x/y ≤ L) : x/L ≤ y :=
    (div_le_iff₀ hl).mpr (by rw [mul_comm]; exact (div_le_iff₀ hp).mp hh)
  exact ⟨h₀,he,switch he h₁,h₂,⟨switch (by positivity) h₃,h₄⟩,⟨switch hy h₅,h₆⟩,
    ⟨switch hx h₇,ha⟩,⟨switch (by positivity) h₈,hb⟩,h₉⟩

end KineticCanards.Passage
