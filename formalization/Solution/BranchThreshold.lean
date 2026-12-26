module
public import Solution.BranchAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cutoff M is fixed first. The subsequent smallness conditions
are independent of the cell parameter and the radius. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Branch
variable {K b Rm a ε D E R S c C d M η : ℝ}

theorem radius_cube (he : 0 < ε) :
    (M * ε^(1/6:ℝ))^3 = M^3*√ε := by
  rw [mul_pow,← rpow_mul_natCast he.le,sqrt_eq_rpow]
  norm_num

theorem choose_scale (hc : 0 < c) (C : ℝ) :
    ∃ M ≥ 1, ∀ ε > 0, ∀ R ∈ band M Rm ε, History.room c C ε R := by
  let A := 4*(3+2*C)*C
  let M := max 1 (A/c^2)
  have hm : 1 ≤ M := le_max_left _ _
  have hu : A ≤ M*c^2 := (div_le_iff₀ (sq_pos_of_pos hc)).mp (le_max_right _ _)
  have hv : M ≤ M^3 := le_self_pow₀ hm (by norm_num)
  have hh := hu.trans (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
  refine ⟨M,hm,fun ε he R hr => ?_⟩
  have hp := zero_lt_one.trans_le hm
  have h := pow_le_pow_left₀ (by positivity) hr.1 3
  rw [radius_cube he] at h
  unfold History.room
  unfold A at hh
  linarith [mul_le_mul_of_nonneg_right hh (sqrt_nonneg ε),mul_le_mul_of_nonneg_left h (sq_nonneg c)]

theorem sqrt_small (hb : 0 < b) (hp : 0 < β K b) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*C ≤ β K b/4*√(floor K b*ε) := by
  have hf := floor_pos hb hp
  have h₁ : Tendsto (fun ε => √ε*C) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((continuous_sqrt.tendsto 0).mul_const C).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hv : 0 < β K b/4 * √(floor K b) := by positivity
  filter_upwards [h₁.eventually (gt_mem_nhds hv),self_mem_nhdsWithin] with ε he hj
  rw [sqrt_mul hf.le]
  have hh := mul_le_mul_of_nonneg_right he.le (sqrt_nonneg ε)
  linarith [congrArg (fun v => v*C) (sq_sqrt (show 0 ≤ ε from le_of_lt hj))]

theorem log_large : ∀ᶠ ε in 𝓝[>] (0:ℝ), 1 ≤ |Real.log ε| := by
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))] with ε h
  exact le_trans (by linarith : 1 ≤ -Real.log ε) (neg_le_abs _)

variable {L : ℝ}

theorem regime (hK : 128 ≤ K) (hb : 1/2-1/K < b ∧ b < 1/2)
    (hR : 1 < Rm ∧ Rm < 2) (hw : Tilt.Window K b d Rm)
    (ho : regular K b d) (hc : 0 < c) (hC : 0 < C)
    (hfit : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ B, Excursions K b d Rm ε c C B) :
    ∃ M L η e B, Regime K b d Rm c C M L η e B := by
  obtain ⟨η,hη,hgap,hg⟩ := hw.choose_eta hK hb.1
  obtain ⟨L,hL,hlanding⟩ := hw.landing_change hK hR.2
  obtain ⟨M,hM,hroom⟩ := choose_scale (Rm := Rm) hc C
  have hp := beta_pos hK hb.1
  have hb' := b_pos hK hb.1
  have hd := hw.domain.1
  have h₀ : ∀ᶠ ε in 𝓝[>] (0:ℝ), floor K b * ε < d :=
    (((continuous_const.mul continuous_id').tendsto (0:ℝ)).eventually
      (gt_mem_nhds (show floor K b * 0 < d by simpa))).filter_mono nhdsWithin_le_nhds
  have h₁ : ∀ᶠ ε in 𝓝[>] (0:ℝ), a₀ b + η + ε*(2*center b) < Tilt.offset K b d :=
    (((continuous_const.add (continuous_id'.mul continuous_const)).tendsto (0:ℝ)).eventually
      (gt_mem_nhds (show a₀ b + η + 0*(2*center b) < Tilt.offset K b d by simpa))).filter_mono
      nhdsWithin_le_nhds
  have h₂ : ∀ᶠ ε in 𝓝[>] (0:ℝ), 4*hi K b (right C)*ε*(L*d+C*√d) ≤ 1/4 := by
    have ht : Continuous (fun ε : ℝ => 4*hi K b (right C)*ε*(L*d+C*√d)) := by fun_prop
    exact ((ht.tendsto 0).eventually (ge_mem_nhds (by simp : 4*hi K b (right C)*0*(L*d+C*√d) < 1/4))).filter_mono
      nhdsWithin_le_nhds
  have hh := (radius_limit M).eventually (gt_mem_nhds (zero_lt_one.trans hR.1))
  obtain ⟨e,he,hey⟩ := small_right zero_lt_one
    (hfit.and (hh.and (h₀.and (h₁.and (h₂.and (log_large.and (sqrt_small hb' hp C)))))))
  let B : ℝ → Model := fun ε => if h : ε ∈ Ioo 0 e then (hey ε h).1.choose else
    (hey (e/2) ⟨half_pos he.1,half_lt_self he.1⟩).1.choose
  refine ⟨M,L,η,e,B,⟨hK,hb,hw,hg,hη,he.1,hM,hc,hC,fun ε hε => (hey ε hε).2.1,?_⟩⟩
  intro a ha ε hε
  obtain ⟨_,_,hf,ht,hm,hl,hs⟩ := hey ε hε
  have he' : Excursions K b d Rm ε c C (B ε) := by
    unfold B
    rw [dite_eq_left hε]
    exact (hey ε hε).1.choose_spec
  have hv := hg.2.2.2.2.2.2.2.2.2.2 a ha
  refine ⟨hK,hb,hR,⟨hε.1,hε.2.le.trans he.2⟩,hl,hM,hc,hC,hL,hw,hv.1,
    (hv.2 _ hv.1).mpr rfl,?_,he',hroom ε hε.1,hlanding,hm⟩
  intro R hr
  have hrr := band_sub hM hε.1 hr
  exact ⟨hK,hb',hp,hε.1,hC,hf,ha.1,by linarith [ha.2],ho,
    fun D hd => he'.drift _ hd R hrr,fun D hd E he => he'.coarse _ hd _ he R hrr,hs⟩

end KineticCanards.Branch
