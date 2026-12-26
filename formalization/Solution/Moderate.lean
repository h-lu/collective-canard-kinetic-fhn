module
public import Solution.CloudTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A calculus for maps that are continuous with at most polynomial growth. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]


structure Moderate (f : E → F) : Prop where
  cont : Continuous f
  bound : ∃ n : ℕ, ∃ C ≥ 0, ∀ p, ‖f p‖ ≤ C*growth p^n

namespace Moderate
variable {f g : E → F} {u v : E → ℝ}

theorem bounded (hc : Continuous f) {B : ℝ} (hb : ∀ p, ‖f p‖ ≤ B) : Moderate f :=
  ⟨hc,0,|B|,abs_nonneg _,fun p => by simpa using (hb p).trans (le_abs_self _)⟩

theorem compact (hc : Continuous f) (hf : HasCompactSupport f) : Moderate f := by
  obtain ⟨B,hB⟩ := hf.exists_bound_of_continuous hc
  exact bounded hc hB

theorem const (c : F) : Moderate (fun _ : E => c) := bounded continuous_const fun _ => le_rfl
theorem identity : Moderate (fun p : E => p) :=
  ⟨continuous_id,1,1,zero_le_one,fun p => by simp [growth]⟩

theorem poly (hf : Moderate u) : Poly u := hf.bound
theorem major (hf : Moderate f) :
    ∃ n : ℕ, ∃ C ≥ 1, ∀ p, growth (f p) ≤ C*growth p^n := by
  obtain ⟨n,C,hc,h⟩ := hf.bound
  refine ⟨n,1+C,by linarith,fun p => ?_⟩
  unfold growth at *
  rw [add_mul,one_mul]
  exact add_le_add (one_le_pow₀ (by simp)) (h p)

theorem comp (hf : Moderate f) {h : F → G} (hg : Moderate h) : Moderate (fun p => h (f p)) := by
  obtain ⟨n,C,hc,h₁⟩ := hf.major
  obtain ⟨m,B,hb,h₂⟩ := hg.bound
  have : 0 < C := by linarith
  refine ⟨hg.cont.comp hf.cont,n*m,B*C^m,by positivity,fun p => (h₂ _).trans ?_⟩
  rw [pow_mul,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (growth_pos _).le (h₁ _) _) hb

theorem of_le (hf : Moderate f) {g : E → G} (hg : Continuous g) (h : ∀ p, ‖g p‖ ≤ ‖f p‖) :
    Moderate g := by
  obtain ⟨n,C,hc,hf⟩ := hf.bound
  exact ⟨hg,n,C,hc,fun p => (h p).trans (hf p)⟩

theorem of_sum (hf : Moderate f) {g : E → G} (hg : Moderate g) {H : Type*} [NormedAddCommGroup H]
    {k : E → H} (hk : Continuous k) (h : ∀ p, ‖k p‖ ≤ ‖f p‖ + ‖g p‖) : Moderate k := by
  obtain ⟨n,C,hc,hf⟩ := hf.bound
  obtain ⟨m,B,hb,hg⟩ := hg.bound
  refine ⟨hk,n+m,C+B,by positivity,fun p => (h p).trans ?_⟩
  rw [add_mul]
  exact add_le_add ((hf p).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (growth_ge p) (Nat.le_add_right ..)) hc))
    ((hg p).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (growth_ge p) (Nat.le_add_left ..)) hb))

theorem of_prod (hf : Moderate f) {g : E → G} (hg : Moderate g) {H : Type*} [NormedAddCommGroup H]
    {k : E → H} (hk : Continuous k) (h : ∀ p, ‖k p‖ ≤ ‖f p‖ * ‖g p‖) : Moderate k := by
  obtain ⟨n,C,hc,hf⟩ := hf.bound
  obtain ⟨m,B,hb,hg⟩ := hg.bound
  refine ⟨hk,n+m,C*B,by positivity,fun p => (h p).trans ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hf p) (hg p) (norm_nonneg _) ((norm_nonneg _).trans (hf p))

theorem add (hf : Moderate f) (hg : Moderate g) : Moderate (fun p => f p + g p) :=
  hf.of_sum hg (hf.cont.add hg.cont) (fun _ => norm_add_le ..)

theorem sub (hf : Moderate f) (hg : Moderate g) : Moderate (fun p => f p - g p) :=
  hf.of_sum hg (hf.cont.sub hg.cont) (fun _ => norm_sub_le ..)

theorem neg (hf : Moderate f) : Moderate (fun p => -f p) :=
  hf.of_le hf.cont.neg (fun _ => (norm_neg _).le)

theorem pair (hf : Moderate f) {g : E → G} (hg : Moderate g) :
    Moderate (fun p => (f p,g p)) := hf.of_sum hg (hf.cont.prodMk hg.cont)
  (fun _ => max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))

theorem fst {f : E → F × G} (hf : Moderate f) : Moderate (fun p => (f p).1) :=
  hf.of_le hf.cont.fst (fun _ => norm_fst_le _)

theorem snd {f : E → F × G} (hf : Moderate f) : Moderate (fun p => (f p).2) :=
  hf.of_le hf.cont.snd (fun _ => norm_snd_le _)

theorem smul [NormedSpace ℝ F] (hu : Moderate u) (hf : Moderate f) : Moderate (fun p => u p • f p) :=
  hu.of_prod hf (hu.cont.smul hf.cont) (fun _ => (norm_smul _ _).le)

theorem mul (hu : Moderate u) (hv : Moderate v) : Moderate (fun p => u p * v p) := hu.smul hv
theorem pow (hu : Moderate u) (n : ℕ) : Moderate (fun p => u p^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hu

theorem sqroot (hu : Moderate u) : Moderate (fun p => √(u p)) := by
  refine hu.of_sum (const (1:ℝ)) hu.cont.sqrt ?_
  intro p
  rw [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),Real.norm_eq_abs,norm_one]
  rcases le_total (u p) 0 with h|h
  · rw [sqrt_eq_zero_of_nonpos h]; positivity
  nlinarith [sq_sqrt h,le_abs_self (u p)]

theorem protect (hu : Moderate u) (hv : Continuous v) :
    Moderate (fun p => u p/max 1 (v p)) :=
  hu.of_le (hu.cont.div (continuous_const.max hv) (fun _ =>
    (zero_lt_one.trans_le (le_max_left ..)).ne')) fun _ => by
      rw [norm_div,Real.norm_eq_abs (max _ _),abs_of_pos (zero_lt_one.trans_le (le_max_left ..))]
      exact div_le_self (norm_nonneg _) (le_max_left ..)

theorem eval [NormedSpace ℝ F] [NormedSpace ℝ G] {f : E → F →L[ℝ] G} {g : E → F}
    (hf : Moderate f) (hg : Moderate g) : Moderate (fun p => f p (g p)) :=
  hf.of_prod hg (hf.cont.clm_apply hg.cont) (fun _ => ContinuousLinearMap.le_opNorm ..)

theorem coord {f : E → Plane} (hf : Moderate f) (i : Fin 2) : Moderate (fun p => f p i) :=
  hf.of_le ((PiLp.continuous_apply _ _ i).comp hf.cont) fun _ => PiLp.norm_apply_le _ _

theorem plane (hu : Moderate u) (hv : Moderate v) : Moderate (fun p => point (u p) (v p)) :=
  hu.of_sum hv (point_continuous.comp (hu.cont.prodMk hv.cont)) (fun _ => norm_point _)

end Moderate
end KineticCanards.Response
