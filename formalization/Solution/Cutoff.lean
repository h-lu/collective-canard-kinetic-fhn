module

public import Solution.P2Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dilates of one smooth bump with uniform weighted derivative bounds. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
namespace KineticCanards

theorem Test.bound {φ : ℝ → ℝ} (h : Test φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |φ x| ≤ C := by
  obtain ⟨C,hc⟩ := h.compact.exists_bound_of_continuous h.cont
  exact ⟨C,(norm_nonneg _).trans (hc 0),hc⟩

namespace Trunc
def bump : ContDiffBump (0 : ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩

def k (n : ℕ) : ℝ := ((n:ℝ) + 1)⁻¹

def cut (n : ℕ) (x : ℝ) := bump (k n * x)

theorem k_pos (n : ℕ) : 0 < k n := by unfold k; positivity

theorem k_le (n : ℕ) : k n ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem bump_test : Test (bump : ℝ → ℝ) := ⟨bump.contDiff,bump.hasCompactSupport⟩

theorem dilate_test {g : ℝ → ℝ} (hg : Test g) {s : ℝ} (hs : s ≠ 0) :
    Test (fun x => g (s * x)) := by
  refine ⟨hg.smooth.comp (g := g) (f := fun t => s * t) (by fun_prop), ?_⟩
  simpa only [smul_eq_mul] using hg.compact.comp_smul hs

theorem cut_test (n : ℕ) : Test (cut n) := dilate_test bump_test (k_pos n).ne'

theorem cut_le (n : ℕ) (r : ℝ) : |cut n r| ≤ 1 := by
  unfold cut
  rw [abs_of_nonneg bump.nonneg]
  exact bump.le_one

theorem eventually_one (r : ℝ) :
    ∀ᶠ n in atTop, cut n =ᶠ[𝓝 r] (fun _ => (1:ℝ)) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |r|)] with n hn
  filter_upwards [(continuous_abs.continuousAt (x := r)).eventually (gt_mem_nhds hn)] with s hs
  apply bump.one_of_mem_closedBall
  change dist (k n * s) 0 ≤ (1:ℝ)
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (k_pos n),k,inv_mul_le_iff₀ (by positivity)]
  linarith

theorem eventually_cut (r : ℝ) :
    ∀ᶠ n in atTop, cut n r = 1 ∧ deriv (cut n) r = 0 ∧ deriv (deriv (cut n)) r = 0 := by
  filter_upwards [eventually_one r] with n hn
  exact ⟨hn.eq_of_nhds, by rw [hn.deriv_eq]; simp, by rw [hn.deriv.deriv_eq]; simp⟩

theorem cut_deriv (n : ℕ) (r : ℝ) :
    deriv (cut n) r = deriv bump (k n * r) * k n := by
  have h := (bump_test.smooth.differentiable (by simp) (k n * r)).hasDerivAt
  simpa only [mul_one] using! (h.comp r ((hasDerivAt_id' r).const_mul (k n))).deriv

theorem cut_deriv2 (n : ℕ) (r : ℝ) :
    deriv (deriv (cut n)) r = deriv (deriv bump) (k n * r) * k n * k n := by
  rw [show deriv (cut n) = fun s => deriv bump (k n * s) * k n from funext (cut_deriv n)]
  have h := (bump_test.deriv_test.smooth.differentiable (by simp) (k n * r)).hasDerivAt
  simpa only [mul_one] using!
    ((h.comp r ((hasDerivAt_id' r).const_mul (k n))).mul_const (k n)).deriv

/-- The bound on r χ'(r) is what reduces a cubic drift to quadratic growth. -/
structure Bound (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  first : ∀ n r, |deriv (cut n) r| ≤ C
  second : ∀ n r, |deriv (deriv (cut n)) r| ≤ C
  weighted : ∀ n r, |r * deriv (cut n) r| ≤ C

theorem bound_exists : ∃ C, Bound C := by
  obtain ⟨A,ha,hA⟩ := bump_test.deriv_test.bound
  obtain ⟨B,hb,hB⟩ := bump_test.deriv_test.deriv_test.bound
  obtain ⟨E,he,hE⟩ := (bump_test.deriv_test.mul contDiff_id).bound
  refine ⟨A+B+E,by positivity,?_,?_,?_⟩
  · intro n r
    rw [cut_deriv,abs_mul,abs_of_pos (k_pos n)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (k_le _)).trans (by linarith [hA (k n * r)])
  · intro n r
    rw [cut_deriv2, abs_mul, abs_mul, abs_of_pos (k_pos n)]
    have hl := k_le n
    exact (mul_le_of_le_one_right (by have := k_pos n; positivity) hl).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hl).trans (by linarith [hB (k n * r)]))
  · intro n r
    rw [cut_deriv, show r * (deriv bump (k n * r) * k n) =
      (k n * r) * deriv bump (k n * r) by ring]
    exact (hE (k n * r)).trans (by linarith : E ≤ A+B+E)

def ramp (n : ℕ) (r : ℝ) := r * cut n r

theorem ramp_test (n : ℕ) : Test (ramp n) := (cut_test _).mul contDiff_id

theorem ramp_le (n : ℕ) (r : ℝ) : |ramp n r| ≤ |r| := by
  rw [ramp,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (cut_le _ _)

theorem Bound.ramp_deriv_le {C : ℝ} (h : Bound C) (n : ℕ) (r : ℝ) :
    |deriv (ramp n) r| ≤ 1+C := by
  have hd := ((hasDerivAt_id' r).mul ((cut_test n).smooth.differentiable (by simp) r).hasDerivAt)
  have he : deriv (ramp n) r = 1 * cut n r + r * deriv (cut n) r := hd.deriv
  rw [he,one_mul]
  exact (abs_add_le _ _).trans (add_le_add (cut_le _ _) (h.weighted _ _))

theorem eventually_ramp (r : ℝ) :
    ∀ᶠ n in atTop, ramp n r = r ∧ deriv (ramp n) r = 1 := by
  filter_upwards [eventually_one r] with n hn
  have h : ramp n =ᶠ[𝓝 r] id := hn.mono fun s hs => by simp [ramp,hs]
  exact ⟨h.eq_of_nhds,by rw [h.deriv_eq,deriv_id]⟩

end Trunc
end KineticCanards
