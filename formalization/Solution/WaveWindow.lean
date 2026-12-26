module
public import Solution.WaveAverage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Geometry of a short frequency segment, of length z⁻² in its parameter. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

theorem short {z : ℝ} (hz : 2 ≤ z) :
    1/z^2 ∈ Icc (0:ℝ) (1/2) ∧ 1/z^2*z^2 = 1 := by
  have hp : 0 < z := by linarith
  refine ⟨⟨by positivity,(div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_⟩,
    div_mul_cancel₀ _ (by positivity)⟩
  nlinarith

theorem short_clock {z s : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) (hz : 2 ≤ z)
    (hs : s ∈ Icc (-(1/z^2)) (0:ℝ)) : 1 + b*s ∈ Icc (1/2 : ℝ) 1 := by
  have ht := (short hz).1.2
  constructor
  · nlinarith [hs.1,hs.2,hb.2]
  · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hb.1.le hs.2)

theorem short_rate {z s : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hz : 2 ≤ z)
    (hs : s ∈ Icc (-(1/z^2)) (0:ℝ)) :
    rate b ε s ∈ Icc (1/ε) (2/ε) := by
  obtain ⟨h₀,h₁⟩ := short_clock hb hz hs
  have h : 0 < 1 + b*s := by linarith
  unfold rate
  constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> nlinarith

theorem short_norm {z s : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) (hz : 2 ≤ z)
    (hs : s ∈ Icc (-(1/z^2)) (0:ℝ)) {k : Plane} (hk : z^4 ≤ ‖k‖) :
    (z/2)^4 ≤ ‖line k (bend b k) s‖ := by
  let r := line k (bend b k) s
  have h0 : |r 0| ≤ ‖r‖ := PiLp.norm_apply_le r 0
  have h1 : |r 1| ≤ ‖r‖ := PiLp.norm_apply_le r 1
  have hy : |k 1| ≤ 2*‖r‖ := by
    obtain ⟨hh,_⟩ := short_clock hb hz hs
    rw [show r 1 = _ from line_y b k s,abs_mul,abs_of_pos (show 0 < 1+b*s by linarith)] at h1
    nlinarith [abs_nonneg (k 1)]
  have hx : |k 0| ≤ 3*‖r‖ := by
    have hs' : |s| ≤ 1 := by rw [abs_of_nonpos hs.2]; linarith [(short hz).1.2,hs.1]
    have hv := mul_le_of_le_one_right (abs_nonneg (k 1)) hs'
    have he : k 0 = r 0 + k 1*s := by rw [show r 0 = _ from line_x b k s]; ring
    nth_rw 1 [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith
  have hn := point_norm_le (k 0) (k 1)
  rw [point_eta] at hn
  change _ ≤ ‖r‖
  linarith [norm_nonneg r]

def Decay (n : ℕ) (F : ℝ → Plane → ℂ) :=
  ∃ C ≥ 0, ∀ (t : ℝ) (k : Plane) (z : ℝ), 0 < z → z^4 ≤ ‖k‖ → z^n * ‖F t k‖ ≤ C

namespace Decay
variable {F G : ℝ → Plane → ℂ} {n : ℕ}

theorem add (hf : Decay n F) (hg : Decay n G) : Decay n (fun t k => F t k + G t k) := by
  obtain ⟨A,hA,ha⟩ := hf
  obtain ⟨B,hB,hb⟩ := hg
  refine ⟨A+B,by positivity,fun t k z hz hk => ?_⟩
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (show 0 ≤ z^n by positivity)).trans
  rw [mul_add]
  exact add_le_add (ha t k z hz hk) (hb t k z hz hk)

theorem mul {g : ℝ → ℂ} {R : ℝ} (hr : ∀ t, ‖g t‖ ≤ R) (hf : Decay n F) :
    Decay n (fun t k => g t * F t k) := by
  obtain ⟨A,hA,ha⟩ := hf
  have hR := (norm_nonneg _).trans (hr 0)
  refine ⟨R*A,by positivity,fun t k z hz hk => ?_⟩
  rw [norm_mul,mul_left_comm]
  exact mul_le_mul (hr t) (ha t k z hz hk) (by positivity) hR

theorem const (c : ℂ) (hf : Decay n F) : Decay n (fun t k => c * F t k) :=
  mul (R := ‖c‖) (fun _ => le_rfl) hf

theorem on_line (hb : b ∈ Ioc (0:ℝ) 1) (hf : Decay n F) :
    ∃ C ≥ 0, ∀ (t : ℝ) (k : Plane) (z : ℝ), 2 ≤ z → z^4 ≤ ‖k‖ →
      ∀ s ∈ Icc (-(1/z^2)) (0:ℝ), ‖(z^n) • F t (line k (bend b k) s)‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := hf
  refine ⟨2^n*A,by positivity,fun t k z hz hk s hs => ?_⟩
  have hp : 0 < z := by linarith
  have hh := ha t _ (z/2) (by positivity) (short_norm hb hz hs hk)
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ z^n)]
  convert mul_le_mul_of_nonneg_left hh (show 0 ≤ (2:ℝ)^n by positivity) using 1
  rw [← mul_assoc,← mul_pow,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end Decay

end KineticCanards.Transform
