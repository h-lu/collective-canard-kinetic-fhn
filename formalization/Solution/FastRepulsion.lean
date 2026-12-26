module
public import Solution.FastAttraction
import Mathlib.Tactic.Linarith

/-!
The amplifying side. Starting with the Gibbs distribution at a slightly
higher input gives a forward mean barrier. Iterating the improvement on
tails produces escape by a radius independent of this initial perturbation.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace KineticCanards.Fast
open Gibbs

variable {K D b a n c d R : ℝ} {hK : 128 ≤ K} {hd : 0 < D}
    {ζ : Measure ℝ} [IsProbabilityMeasure ζ] (hζ : MemLp id 2 ζ)
    (H : Sync hK hd b a) (hf : Feedback .middle K D ζ n c d)
    (hn : fixedMean K D n ζ) (hc : 0 < c)

omit [IsProbabilityMeasure ζ] in
theorem middle_sign (hf : Feedback .middle K D ζ n c d) (hn : fixedMean K D n ζ)
    (hR : R ∈ Ioc 0 d) :
    n+R+c*R ≤ average K D ζ (n+R) := by
  obtain ⟨h₁,h₂⟩ := hR
  have hu := hf n (n+R) (by linarith) (by linarith) (by linarith)
  change average K D ζ n = n at hn
  simp only [Side.orientation,hn] at hu
  linarith

include H hf hn hc

theorem Sync.repel {ν : ℝ → Law} (hν : FP K b a 0 D (Ici 0) ν)
    (hR : R ∈ Ioc 0 d) (h₀ : ν 0 = joint hK hd (n+R) hζ) :
    ∀ t ≥ 0, n+R < x (ν t) := by
  have hhi := middle_sign hf hn hR
  have he : x (ν 0) = average K D ζ (n+R) := by rw [h₀,joint_mean]; rfl
  have hp := mul_pos hc hR.1
  have ht : ∀ t ≥ 0, -x (ν t) < -(n+R) := by
    apply trap (f := fun t => -x (ν t)) hν.1.meanX.neg (by linarith)
    intro t ht hm
    have hb := H.initial_mean hν hζ (m := n+R) (n := n+R) ht (σ := -1)
      (by norm_num) (by linarith) (fun v hv => by linarith [hm v hv])
    rw [h₀,w₂_self] at hb
    linarith
  exact fun t ht' => neg_lt_neg_iff.mp (ht t ht')

include hζ in
theorem Sync.improve_middle {ν : ℝ → Law} (hν : FP K b a 0 D (Ici 0) ν)
    (hr : recovery (ν 0) = ζ) (hR : R ∈ Ioc 0 d)
    (hm : ∀ᶠ t in atTop, n+R ≤ x (ν t)) :
    ∀ᶠ t in atTop, n+(1+c/2)*R ≤ x (ν t) := by
  have hhi := middle_sign hf hn hR
  have he := H.late_mean hζ hν hr (n := n+R) (σ := -1) (by norm_num)
    (half_pos (mul_pos hc hR.1)) (hm.mono fun t ht => by linarith)
  filter_upwards [he] with t ht
  linarith

theorem Sync.escape {ν : ℝ → Law} (hν : FP K b a 0 D (Ici 0) ν)
    (hR : R ∈ Ioc 0 d) (h₀ : ν 0 = joint hK hd (n+R) hζ) :
    ∃ t > 0, n+d ≤ x (ν t) := by
  by_contra! h
  have hr : recovery (ν 0) = ζ := by rw [h₀,joint_recovery]
  let y := 1+c/2
  have hy : 1 < y := by unfold y; linarith
  have he {s : ℝ} (hs : ∀ᶠ t in atTop, n+s ≤ x (ν t)) : s < d := by
    obtain ⟨t,ht,ht'⟩ := (hs.and (eventually_gt_atTop 0)).exists
    linarith [h t ht']
  have hstep (k : ℕ) : ∀ᶠ t in atTop, n + y^k * R ≤ x (ν t) := by
    induction k with
    | zero =>
      rw [pow_zero,one_mul]
      exact (eventually_ge_atTop 0).mono fun t ht => (H.repel hζ hf hn hc hν hR h₀ t ht).le
    | succ k ih =>
      have h₁ := mul_pos (pow_pos (zero_lt_one.trans hy) k) hR.1
      rw [pow_succ',mul_assoc]
      exact H.improve_middle hζ hf hn hc hν hr ⟨h₁,(he ih).le⟩ ih
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (d/R) hy
  exact ((div_lt_iff₀ hR.1).mp hk).not_ge (he (hstep k)).le

theorem Sync.unstable_middle (hw : wellPosed K b a 0 D) (hd' : 0 < d) :
    unstableInFibre K b a D (joint hK hd n hζ) := by
  refine ⟨d,hd',?_⟩
  intro r hr
  let R := min d (r/4)
  have hR : R ∈ Ioc 0 d := ⟨lt_min hd' (by positivity),min_le_left _ _⟩
  obtain ⟨ν,h₀,hν,_⟩ := hw (joint hK hd (n+R) hζ)
  obtain ⟨t,ht,hx⟩ := H.escape hζ hf hn hc hν hR h₀
  refine ⟨ν,hν,by rw [h₀,joint_recovery,joint_recovery],⟨?_,?_⟩,t,ht,?_⟩
  · have hi := H.repel hζ hf hn hc hν hR h₀ 0 le_rfl
    apply lt_of_lt_of_le _ (x_bound _ _)
    rw [joint_fixed hK hd _ hζ hn]
    exact abs_pos.mpr (by linarith [hR.1])
  · rw [h₀]
    apply (joint_le hK hd hζ _ _).trans_lt
    rw [add_sub_cancel_left,abs_of_pos hR.1]
    linarith [show R ≤ r/4 from min_le_right _ _]
  · apply le_trans _ (x_bound _ _)
    rw [joint_fixed hK hd _ hζ hn]
    exact le_trans (by linarith) (le_abs_self _)

end KineticCanards.Fast
