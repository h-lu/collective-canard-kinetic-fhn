module
public import Solution.ScalarResolvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Linearity and integration by parts against the centered Gibbs weight. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Poisson

variable {K σ x u : ℝ} {F G : TestFn}

variable {p : Base} {c : ℝ}

theorem E_eq (K : ℝ) (F : TestFn) (p : Base) : E K F p = (∫ u, weight K F p u)/Z K p := by
  rw [E,raw,Measure.restrict_univ]

theorem E_congr (K : ℝ) (h : ∀ u, F (p,u) = G (p,u)) : E K F p = E K G p := by
  rw [E_eq,E_eq]
  simp only [weight,h]

theorem E_add (hK : 128 ≤ K) (h : Regular F) (g : Regular G) (p : Base) :
    E K (fun y => F y + G y) p = E K F p + E K G p := by
  rw [E_eq,E_eq,E_eq,← add_div,← integral_add (integrable hK h p) (integrable hK g p)]
  simp [weight,add_mul]

theorem E_sub (hK : 128 ≤ K) (h : Regular F) (g : Regular G) (p : Base) :
    E K (fun y => F y - G y) p = E K F p - E K G p := by
  rw [E_eq,E_eq,E_eq,← sub_div,← integral_sub (integrable hK h p) (integrable hK g p)]
  simp [weight,sub_mul]

theorem E_mul (K : ℝ) (p : Base) (c : ℝ) :
    E K (fun y => c * F y) p = c * E K F p := by
  simp only [E_eq,weight,mul_assoc,integral_const_mul,mul_div_assoc]

theorem E_nonneg (hK : 128 ≤ K) (h : ∀ u, 0 ≤ F (p,u)) : 0 ≤ E K F p := by
  rw [E_eq]
  exact div_nonneg (integral_nonneg fun u => mul_nonneg (h u) (ρ_pos _ _).le) (Z_pos hK p).le

theorem Vanishes.mean (h : Vanishes K F) (p : Base) : E K F p = 0 := by rw [E,h,zero_div]

theorem regular_generator (hK : 128 ≤ K) (h : Regular F) : Regular (generator K F) :=
  ((h.dir _).dir _).add ((regular_A hK).mul (h.dir _))

theorem voltage_mul (h : Regular F) (g : Regular G) :
    voltage (fun y => F y * G y) = fun y => F y*voltage G y + G y*voltage F y :=
  dir_mul h.smooth g.smooth _

theorem voltage_coord : voltage coord = fun _ => 1 := by
  ext ⟨p,u⟩
  exact (voltage_deriv regular_coord p u).unique (hasDerivAt_id' u)

theorem Regular.volt (h : Regular F) : Regular (voltage F) := h.dir _
theorem Regular.par (h : Regular F) (v : Base) : Regular (paramDir v F) := h.dir _

theorem ibp (hK : 128 ≤ K) (h : Regular F) (p : Base) :
    E K (voltage F) p + E K (fun y => A K y*F y) p = 0 := by
  have hd (u : ℝ) : HasDerivAt (weight K F p)
      (weight K (fun y => voltage F y + A K y * F y) p u) u := by
    convert! (voltage_deriv h p u).mul (ρ_deriv K p u) using 1
    unfold weight
    ring
  have hg := (regular_A hK).mul h
  have hh := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (integrable hK ((h.dir _).add hg) p) (integrable hK h p)
  rw [← E_add hK h.volt hg,E_eq,hh,zero_div]

theorem symm (hK : 128 ≤ K) (h : Regular F) (g : Regular G) (p : Base) :
    E K (fun y => F y*generator K G y) p = -E K (fun y => voltage F y*voltage G y) p := by
  have h₁ := h.mul (regular_generator hK g)
  have h₂ := h.volt.mul g.volt
  have hg : Regular (voltage G) := g.dir _
  have h₃ := (regular_A hK).mul (h.mul hg)
  have he : (fun y => F y*generator K G y + voltage F y*voltage G y) =
      fun y => voltage (fun z => F z * voltage G z) y + A K y*(F y*voltage G y) := by
    funext y
    rw [voltage_mul h hg,generator]
    ring
  rw [eq_neg_iff_add_eq_zero,← E_add hK h₁ h₂,he,E_add hK (h.mul hg).volt h₃]
  exact ibp hK (h.mul hg) p

end KineticCanards.Poisson
