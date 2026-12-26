module

public import Solution.Cutoff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Coordinate separated spatial tests and their exact spatial generators. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace KineticCanards

def separated (g φ : ℝ → ℝ) (p : Plane) := g (p 0) * φ (p 1)

theorem Test.separated_test {g φ : ℝ → ℝ} (hg : Test g) (hφ : Test φ) :
    Test (separated g φ) := by
  constructor
  · have h₀ : ContDiff ℝ ∞ (fun p : Plane => p 0) := by fun_prop
    have h₁ : ContDiff ℝ ∞ (fun p : Plane => p 1) := by fun_prop
    exact (hg.smooth.comp h₀).mul (hφ.smooth.comp h₁)
  · have hc := (hg.compact.isCompact.prod hφ.compact.isCompact).image point_continuous
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hc.isClosed
    intro p hp
    have hh := mul_ne_zero_iff.mp (show g (p 0) * φ (p 1) ≠ 0 from hp)
    exact ⟨(p 0,p 1),⟨subset_tsupport g hh.1,subset_tsupport φ hh.2⟩,point_eta p⟩

theorem separated_dV {g φ : ℝ → ℝ} (hg : Test g) (hφ : Test φ) :
    dV (separated g φ) = separated (deriv g) φ := by
  ext p
  have h := dV_slice (hg.separated_test hφ).smooth (p 0) (p 1)
  rw [point_eta] at h
  rw [← h]
  change deriv (fun v => g v * φ (p 1)) (p 0) = _
  exact deriv_mul_const_field _

theorem separated_dW {g φ : ℝ → ℝ} (hg : Test g) (hφ : Test φ) :
    dW (separated g φ) = separated g (deriv φ) := by
  ext p
  have h := dW_slice (hg.separated_test hφ).smooth (p 0) (p 1)
  rw [point_eta] at h
  rw [← h]
  change deriv (fun w => g (p 0) * φ w) (p 1) = _
  exact deriv_const_mul_field _

def recoveryDrift (b a ε : ℝ) (p : Plane) := ε * (p 0 + a - b * p 1)

def voltageDrift (K m : ℝ) (p : Plane) := f (p 0) - p 1 - K * (p 0 - m)

theorem separated_spatial {g φ : ℝ → ℝ} (hg : Test g) (hφ : Test φ)
    (K b a ε D m : ℝ) (p : Plane) :
    spatial K b a ε D m (separated g φ) p =
      (voltageDrift K m p * deriv g (p 0)) * φ (p 1) +
      recoveryDrift b a ε p * (g (p 0) * deriv φ (p 1)) +
      D * (deriv (deriv g) (p 0) * φ (p 1)) := by
  unfold spatial
  rw [separated_dV hg hφ,separated_dW hg hφ,separated_dV hg.deriv_test hφ]
  unfold voltageDrift recoveryDrift separated
  ring

theorem recoveryDrift_bound (b a ε : ℝ) (p : Plane) :
    |recoveryDrift b a ε p| ≤ |ε| * (1 + |a| + |b|) * envelope p := by
  rw [recoveryDrift, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul,add_mul,add_mul,one_mul]
  exact add_le_add ((abs_add_le _ _).trans (add_le_add (coord_le_envelope _ _)
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_envelope _))))
    (mul_le_mul_of_nonneg_left (coord_le_envelope _ _) (abs_nonneg _))

theorem voltageDrift_cut_bound {C : ℝ} (h : Trunc.Bound C) (K m : ℝ) (p : Plane) (n : ℕ) :
    |voltageDrift K m p * deriv (Trunc.cut n) (p 0)| ≤
      ((2 + |K| * (1 + |m|)) * C + C) * envelope p := by
  let v := p 0
  let d := deriv (Trunc.cut n) v
  let M := envelope p
  have hc := h.nonneg
  have h₀ : |v| ≤ M := coord_le_envelope _ _
  have h₁ : |p 1| ≤ M := coord_le_envelope _ _
  have h₂ : 1 ≤ M := one_le_envelope _
  have h₃ : |m| ≤ |m| * M := le_mul_of_one_le_right (abs_nonneg _) h₂
  have h₄ : |v| ^ 2 ≤ M := (pow_le_pow_left₀ (abs_nonneg _) (p.norm_apply_le 0) 2).trans
    (le_add_of_nonneg_left zero_le_one)
  have hlin : |v - p 1 - K * (v - m)| ≤ (2 + |K| * (1 + |m|)) * M := by
    apply (abs_sub _ _).trans
    rw [abs_mul,add_mul, two_mul, mul_assoc,add_mul,one_mul]
    exact add_le_add ((abs_sub _ _).trans (add_le_add h₀ h₁))
      (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₀ h₃)) (abs_nonneg _))
  have h5 : |v * d| ≤ C := h.weighted n _
  have h6 : |d| ≤ C := h.first n _
  have h7 : |v^2 / 3 * (v*d)| ≤ M * C := by
    rw [abs_mul, abs_div, abs_pow]
    exact mul_le_mul (by rw [abs_of_pos (by norm_num : (0:ℝ) < 3)]; linarith)
      h5 (abs_nonneg _) (zero_le_one.trans h₂)
  have h8 := mul_le_mul hlin h6 (abs_nonneg _) ((abs_nonneg _).trans hlin)
  rw [← abs_mul] at h8
  change |(v - v^3 / 3 - p 1 - K * (v-m)) * d| ≤ _ * M
  rw [show (v - v^3 / 3 - p 1 - K * (v-m)) * d =
    (v - p 1 - K * (v-m)) * d - v^2/3 * (v*d) by ring]
  exact (abs_sub _ _).trans (by linarith)

end KineticCanards
