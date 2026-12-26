module
public import Solution.RiseWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Conditions local to a rising middle arc. The frozen mean may be
selected anew at the end of each short time window. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.Rise
open Gibbs Driven

def margin (K γ : ℝ) := γ / (256*(K+1))

variable {K D γ b ε h T R t u : ℝ}

theorem margin_pos (hK : 128 ≤ K) (hg : 0 < γ) : 0 < margin K γ := by
  unfold margin
  exact div_pos hg (by linarith)

theorem margin_le (hK : 128 ≤ K) (hg : 0 < γ) : margin K γ ≤ γ/256 := by
  unfold margin
  exact div_le_div_of_nonneg_left hg.le (by norm_num) (by linarith)

theorem margin_eq (hK : 128 ≤ K) (γ : ℝ) : (K+1)*margin K γ = γ/256 := by
  have hk : 0 < K+1 := by linarith
  unfold margin
  field_simp

def Band (hK : 128 ≤ K) (hd : 0 < D) (γ T : ℝ) (μ : ℝ → Law) : Prop :=
  ∀ t ∈ Icc 0 T, ∃ m r, Regular .middle K D m γ r ∧ ∀ s ∈ Icc 0 t, t-s ≤ 1/γ →
    W₂ (μ s) (base hK hd m) ≤ margin K γ

structure Rates (K b ε γ : ℝ) : Prop where
  stiff : 128 ≤ K
  damp : 0 ≤ b
  slow : ε ∈ Ioc (0:ℝ) 1
  positive : 0 < γ
  size : γ ≤ 1/2
  small : ε*(1+K^2/(γ/2)) ≤ 1
  tolerance : 8*ε/γ ≤ margin K γ

theorem rates_eventually (hK : 128 ≤ K) (hb : 0 ≤ b) (hg : 0 < γ) (hγ : γ ≤ 1/2) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Rates K b ε γ := by
  have hu : Continuous (fun ε => ε*(1+K^2/(γ/2))) := by fun_prop
  have hv : Continuous (fun ε : ℝ => 8*ε/γ) := by fun_prop
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    ((hu.tendsto 0).eventually (gt_mem_nhds (show 0*(1+K^2/(γ/2)) < 1 by simp))).filter_mono
      nhdsWithin_le_nhds,
    ((hv.tendsto 0).eventually (gt_mem_nhds (show 8*0/γ < margin K γ by
      simpa using margin_pos hK hg))).filter_mono nhdsWithin_le_nhds] with ε hε hu' hv'
  exact ⟨hK,hb,⟨hε.1,hε.2.le⟩,hg,hγ,le_of_lt hu',le_of_lt hv'⟩

theorem Rates.control (H : Rates K b ε γ) (hh : 0 < h) (hs : h ≤ R) :
    Control K b ε h (γ/2) R (8*ε/γ) := by
  have he := H.slow.1
  have hg := H.positive
  refine ⟨H.stiff,H.damp,he,half_pos hg,hh,hs,H.small,by positivity,?_⟩
  field_simp
  linarith

theorem Rates.num (H : Rates K b ε γ) : 8*margin K γ ≤ 1/256 := by
  have hk := H.stiff
  have hh := margin_pos hk H.positive
  linarith [margin_eq hk γ,mul_le_mul_of_nonneg_right hk hh.le,H.size]

theorem Rates.flux (H : Rates K b ε γ) {Z W U B : ℝ} (hw : 0 ≤ W)
    (hz : W/8 ≤ Z) (hu : 1+γ/2 ≤ U) (hb : B ≤ margin K γ) :
    2*γ*W ≤ K*Z*(U-1)-2*W*((K+1)*B+8*ε/γ) := by
  have hk := H.stiff
  have hg := H.positive
  have h₁ : 16*W ≤ K*Z := by
    linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ K by linarith),
      mul_le_mul_of_nonneg_right hk hw]
  have h₂ : (K+1)*B+8*ε/γ ≤ γ := by
    linarith [H.tolerance,margin_le hk hg,margin_eq hk γ,
      mul_le_mul_of_nonneg_left hb (show 0 ≤ K+1 by linarith)]
  have h₃ : 16*W*(γ/2) ≤ K*Z*(U-1) := mul_le_mul h₁ (by linarith) (by positivity)
    (by linarith)
  linarith [mul_le_mul_of_nonneg_left h₂ hw,mul_nonneg hg.le hw]

variable {hK : 128 ≤ K} {hd : 0 < D} {ν μ : ℝ → Law} {X Y : ℝ → Space → Plane}

theorem Pair.keep_small (H : Pair K b ε h ν μ X Y) (A : Rates K b ε γ)
    (hh : 0 < h) (hs : 2*h*exp (quick K*T) ≤ margin K γ) (ht : t ∈ Icc 0 T) :
    W₂ (ν t) (μ t) ≤ margin K γ :=
  (H.small A.stiff A.damp A.slow hh ht.1).trans ((mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (quick_pos K).le)) (by positivity)).trans hs)

theorem band_sensitivity {m r : ℝ} (h : Regular .middle K D m γ r)
    (hp : W₂ (μ t) (base hK hd m) ≤ margin K γ)
    (hq : W₂ (ν t) (μ t) ≤ margin K γ) :
    1 ≤ sensitivity K D m (Tilt.graph K D m) (μ t) ∧
    1+γ/2 ≤ sensitivity K D m (Tilt.graph K D m) (ν t) := by
  have hl := sensitivity_ge hK hd h
  have h₁ := (abs_sub_le_iff.mp (sensitivity_bound hK hd
    (show Tilt.graph K D m = _ from rfl) (μ t) (base hK hd m))).2
  have h₂ := (abs_sub_le_iff.mp (sensitivity_bound hK hd
    (show Tilt.graph K D m = _ from rfl) (ν t) (μ t))).2
  constructor <;> linarith [margin_le hK h.pos,h.pos]

end KineticCanards.Rise
