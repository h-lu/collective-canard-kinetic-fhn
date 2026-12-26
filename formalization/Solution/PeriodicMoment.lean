module
public import Solution.NoisePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All moments of an entire periodic weak solution. Forward linear
representation makes the same drift estimate available at every phase. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards
namespace Moments
open Driven Wiener

variable {K b ε a M T D L : ℝ}

theorem energy_shift (hε : ε ∈ Ioc (0:ℝ) 1) (p : Plane) (g : ℝ) (n : ℕ) :
    energy ε (shift g p)^(n+1) ≤
      2^n*2^(n+1)*(energy ε p^(n+1)+(g^2)^(n+1)) := by
  have he := energy_pos hε.1 p
  have hi : energy ε (shift g p) ≤ 2*(energy ε p + g^2) := by
    change ε*(p 0+g)^2 + (p 1)^2 ≤ _
    unfold energy
    linarith [mul_nonneg hε.1.le (sq_nonneg (p 0-g)),sq_nonneg (p 1),
      mul_le_mul_of_nonneg_right hε.2 (sq_nonneg g)]
  apply (pow_le_pow_left₀ (energy_pos hε.1 _) hi (n+1)).trans
  rw [mul_pow,mul_comm (2^n),mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_pow_le he (sq_nonneg _) _) (by positivity)

theorem period_time (hL : 0 < L) {c B : ℝ} (hc : 0 < c) :
    ∃ j : ℕ, B * exp (-(c*(j*L))) ≤ 1/2 := by
  have ht : Tendsto (fun j : ℕ => c*(j*L)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hL).const_mul_atTop hc
  have he := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul B
  rw [mul_zero] at he
  exact (he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists.imp
    (fun _ h => le_of_lt h)

theorem state_drift (hr : Driven.Range K b ε) (hb : b ∈ Ioc (0:ℝ) 1)
    (hε : 0 < ε) (m : Signal) (hm : ∀ s ≥ 0, |m s| ≤ M)
    (hT : 0 ≤ T) (n : ℕ) (ht : 2^n*2^(n+1)*exp (-(ε*b/2*T)) ≤ 1/2)
    (p : Plane) (ω : Ω) :
    energy ε (state hr a m p (noise D ω) T)^(n+1) ≤
      energy ε p^(n+1)/2 + bill K b a ε D M T n ω := by
  have he := power_path hr hb hε m hm p (noise D ω) (a := a) n hT
  apply (energy_shift ⟨hε,hr.slow.2⟩ _ _ n).trans
  unfold bill
  linarith [mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2^n*2^(n+1) by positivity),
    mul_le_mul_of_nonneg_right ht (pow_nonneg (energy_pos hε p) (n+1))]

theorem energy_moment (hr : Driven.Range K b ε) (hb : b ∈ Ioc (0:ℝ) 1)
    (hε : 0 < ε) (hD : 0 ≤ D) {μ : ℝ → Law} (hf : FP K b a ε D univ μ)
    (hP : Function.Periodic μ L) (hL : 0 < L) (n : ℕ) :
    ∃ C, ∀ t, Integrable (fun p => energy ε p^(n+1)) (μ t).val ∧
      (∫ p, energy ε p^(n+1) ∂(μ t).val) ≤ C := by
  have hx := (continuousOn_univ.mp hf.1.meanX).abs
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le)
    hx.continuousOn
  let M := |x (μ s)|
  have hm (t : ℝ) : |x (μ t)| ≤ M := by
    obtain ⟨u,hu,he⟩ := hP.exists_mem_Ico₀ hL t
    rw [he]
    exact hs (Ico_subset_Icc_self hu)
  obtain ⟨j,hj⟩ := period_time hL (B := 2^n*2^(n+1)) (c := ε*b/2) (half_pos (mul_pos hε hb.1))
  let T := j*L
  have hT : 0 ≤ T := by unfold T; positivity
  let B := bill K b a ε D M T n
  have hi := bill_int K b a ε M hD hT n
  refine ⟨2*∫ ω, B ω ∂P,?_⟩
  intro t
  let : IsProbabilityMeasure _ := (μ t).property.1
  obtain ⟨m,hm',he⟩ := restart_representation hr hD hf TimeDomain.entire (u := t) (subset_univ _)
  have hm'' (r : ℝ) (hr : 0 ≤ r) : |m r| ≤ M := by
    have he' := hm' (r+t) (by linarith)
    rw [add_sub_cancel_right] at he'
    rw [he']
    exact hm _
  have he' := he (T+t) (by linarith)
  rw [add_sub_cancel_right,add_comm T,(hP.nat_mul j) t] at he'
  have hy := evolution_map hr a hD m (μ t) hT
  rw [← he'] at hy
  have hh := stationary_drift (X := Prod.fst) (q := μ t) measurePreserving_fst hy
    (F := fun p => energy ε p^(n+1)) (by unfold energy; fun_prop)
    (fun p => pow_nonneg (energy_pos hε p) _) (hi.comp_snd (μ t).val)
    (fun z => bill_nonneg hb.1 hε _ _ _ _ _ _ z.2)
    (fun z => state_drift hr hb hε m hm'' hT n hj z.1 z.2)
  simpa only [integral_fun_snd,probReal_univ,one_smul,B] using! hh

end Moments
end KineticCanards
