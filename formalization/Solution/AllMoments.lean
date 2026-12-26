module
public import Solution.PeriodicMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Growth bounds for noncompact tests of the periodic solution. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards

def UniformMoments (μ : ℝ → Law) : Prop :=
  ∀ n : ℕ, ∃ C ≥ 0, ∀ t : ℝ, Integrable (fun p => envelope p ^ n) (μ t).val ∧
    (∫ p, envelope p ^ n ∂(μ t).val) ≤ C

theorem envelope_pos (p : Plane) : 0 < envelope p := zero_lt_one.trans_le (one_le_envelope p)

theorem FP.periodic_moments {K b a ε D L : ℝ} {μ : ℝ → Law} (hf : FP K b a ε D univ μ)
    (hP : Function.Periodic μ L) (hL : 0 < L) (hK : 128 ≤ K)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) 1) (hD : 0 ≤ D) :
    UniformMoments μ := by
  have hr : Driven.Range K b ε := ⟨hK,hb.1.le,he.1.le,he.2⟩
  intro n
  cases n with
  | zero =>
    refine ⟨1,zero_le_one,fun t => ?_⟩
    let : IsProbabilityMeasure _ := (μ t).property.1
    simp
  | succ n =>
    obtain ⟨C,hC⟩ := Moments.energy_moment hr hb he.1 hD hf hP hL n
    let B := ε⁻¹^(n+1)
    have he' := he.1
    have hB : 0 ≤ B := by unfold B; positivity
    have hh (p : Plane) : envelope p^(n+1) ≤ 2^n*(1 + B*Moments.energy ε p^(n+1)) := by
      have hi : ‖p‖^2 ≤ ε⁻¹ * Moments.energy ε p := by
        rw [le_inv_mul_iff₀ he',Moments.energy,EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
        linarith [mul_le_mul_of_nonneg_right he.2 (sq_nonneg (p 1))]
      have hj := pow_le_pow_left₀ (sq_nonneg _) hi (n+1)
      rw [mul_pow] at hj
      have hk := add_pow_le zero_le_one (sq_nonneg ‖p‖) (n+1)
      rw [one_pow,Nat.add_sub_cancel] at hk
      exact hk.trans (mul_le_mul_of_nonneg_left (add_le_add_right hj _) (by positivity))
    refine ⟨2^n*(1+B*|C|),by positivity,fun t => ?_⟩
    let : IsProbabilityMeasure _ := (μ t).property.1
    have hi : Integrable (fun p => 1+B*Moments.energy ε p^(n+1)) (μ t).val :=
      (integrable_const _).add ((hC t).1.const_mul B)
    have hj := hi.const_mul ((2:ℝ)^n)
    have hg : Integrable (fun p => envelope p^(n+1)) (μ t).val := by
      apply hj.mono' (by unfold envelope; fun_prop)
      refine ae_of_all _ fun p => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (envelope_pos p).le _)]
      exact hh p
    refine ⟨hg,(integral_mono hg hj hh).trans ?_⟩
    rw [integral_const_mul,integral_add (integrable_const _) ((hC t).1.const_mul B),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left ((hC t).2.trans (le_abs_self _)) hB) _) (by positivity)

namespace Moments

variable {ι : Type*}

def Growth (F : ι → Plane → ℝ) : Prop :=
  ∃ n : ℕ, ∃ C ≥ 0, ∀ i p, |F i p| ≤ C*envelope p^n

namespace Growth
variable {F G : ι → Plane → ℝ}

theorem bounded {C : ℝ} (h : ∀ i p, |F i p| ≤ C) : Growth F :=
  ⟨0,|C|,abs_nonneg _,fun i p => by simpa using (h i p).trans (le_abs_self C)⟩

theorem const (c : ℝ) : Growth (fun _ : ι => fun _ => c) := bounded fun _ _ => le_rfl

theorem coord (i : Fin 2) : Growth (fun _ : ι => fun p => p i) :=
  ⟨1,1,zero_le_one, fun _ p => by simpa using coord_le_envelope p i⟩

theorem add (hF : Growth F) (hG : Growth G) : Growth (fun i p => F i p+G i p) := by
  obtain ⟨n,C,hC,hf⟩ := hF
  obtain ⟨m,B,hB,hg⟩ := hG
  refine ⟨n+m,C+B,by positivity,fun i p => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add
    ((hf _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_envelope p)
      (Nat.le_add_right n m)) hC))
    ((hg _ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_envelope p)
      (Nat.le_add_left m n)) hB))

theorem mul (hF : Growth F) (hG : Growth G) : Growth (fun i p => F i p*G i p) := by
  obtain ⟨n,C,hC,hf⟩ := hF
  obtain ⟨m,B,hB,hg⟩ := hG
  refine ⟨n+m,C*B,by positivity,?_⟩
  intro i p
  rw [abs_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hf i p) (hg i p) (abs_nonneg _) ((abs_nonneg _).trans (hf i p))

end Growth
end Moments
end KineticCanards
