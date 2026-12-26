module
public import Solution.SeamTwin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Response for a positive but nonconstant coefficient of the unknown drift. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Speed
variable {a b c d r s u x y t T N : ℝ}

namespace Seam
variable {L J H M A B δ : ℝ} {D E F G Y Z : ℝ → ℝ}

def integrate (a : ℝ) (D F : ℝ → ℝ) (t : ℝ) : ℝ :=
  let k := integralPath (fun s => D (max a (min s 1)))
  let X := integralPath (fun s => F (max a (min s 1))*exp (k s))
  (X t-X a)/exp (k t)

theorem integrate_zero (a : ℝ) (D F : ℝ → ℝ) : integrate a D F a = 0 := by simp [integrate]

theorem integrate_eq (ha : a ≤ 1) (hd : ContinuousOn D (Icc a 1))
    (hf : ContinuousOn F (Icc a 1)) : Equation a D (integrate a D F) F := by
  let p (s : ℝ) := max a (min s 1)
  have cp : Continuous p := by unfold p; fun_prop
  have hp : ∀ t : ℝ, p t ∈ Icc a 1 := fun _ =>
    ⟨le_max_left _ _,max_le ha (min_le_right _ _)⟩
  have hD := hd.comp_continuous cp hp
  have hF := hf.comp_continuous cp hp
  let X (s : ℝ) := exp (integralPath (D ∘ p) s)
  have hx : Continuous X := continuous_exp.comp (integral_cont hD)
  have hpos (s : ℝ) : 0 < X s := exp_pos _
  let g := (F ∘ p)*X
  have hg : Continuous g := hF.mul hx
  let Y := integralPath g
  refine ⟨((integral_cont hg).sub continuous_const).continuousOn.div
    hx.continuousOn (fun t _ => (hpos t).ne'),fun t ht => ?_⟩
  have he : p t = t := by unfold p; rw [min_eq_left ht.2.le,max_eq_right ht.1.le]
  have hk : HasDerivAt X (X t*D t) t := by
    simpa only [Function.comp_apply,he] using! (integral_deriv hD t).exp
  convert! ((integral_deriv hg t).sub_const (Y a)).div hk (hpos t).ne' using 1
  change F t-D t*((Y t-Y a)/X t) = (F (p t)*X t*X t-(Y t-Y a)*(X t*D t))/X t^2
  have := hpos t
  rw [he]
  field_simp

theorem gain_lower (S : Window a c N) (hL : 0 < L) (hB : 0 < B)
    (hd : ContinuousOn D (Icc a 1)) (hf : ContinuousOn F (Icc a 1))
    (hD : ∀ t ∈ Ioo a 1, D t ∈ Icc 0 (L*drag N t))
    (hF : ∀ t ∈ Ioo a 1, B ≤ F t) :
    B*((1/√N)/(1+L)) ≤ integrate a D F 1 := by
  obtain ⟨X,hx⟩ := response_exists S.right.le hd
  have he := integrate_eq S.right.le hd hf
  refine (mul_le_mul_of_nonneg_left (hx.lower S hL hD) hB.le).trans ?_
  apply compare (continuousOn_const.mul hx.cont) he.1
    (by simp [hx.zero,integrate_zero]) _ (right_mem_Icc.mpr S.right.le)
  intro z hz h
  refine ⟨_,_,(hx.deriv z hz).const_mul B,he.2 z hz,?_⟩
  simp only [Pi.mul_apply] at h
  linarith only [hF z hz,mul_le_mul_of_nonneg_left h.le (hD z hz).1]

def corrected (a : ℝ) (D F Y : ℝ → ℝ) (l₀ t : ℝ) :=
  Y t+l₀*integrate a D F t

theorem corrected_eq {l₀ : ℝ} (ha : a ≤ 1)
    (hd : ContinuousOn D (Icc a 1)) (hf : ContinuousOn F (Icc a 1))
    (hy : Equation a D Y (fun t => G t-l₀*F t)) :
    Equation a D (corrected a D F Y l₀) G := by
  have he := integrate_eq ha hd hf
  refine ⟨hy.1.add (continuousOn_const.mul he.1),fun t ht => ?_⟩
  convert! (hy.2 t ht).add ((he.2 t ht).const_mul l₀) using 1
  unfold corrected
  ring

theorem corrected_zero (a : ℝ) (D F Y : ℝ → ℝ) (l₀ : ℝ) :
    corrected a D F Y l₀ a = Y a := by simp [corrected,integrate_zero]

end Seam
end KineticCanards.Speed
