module
public import Solution.WaveIntegral
import Mathlib.Tactic.Ring

/-! Bootstrapping all mixed space-time derivatives of the inverse transform. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace KineticCanards.Transform
open KineticCanards.Dual
open Complex (I)
variable {μ : ℝ → Law} {V W : Plane → ℝ} {K b a ε D : ℝ}

inductive Monomial : (Plane → ℂ) → Prop
  | one : Monomial (fun _ => 1)
  | mul {w} (i : Fin 2) : Monomial w → Monomial (fun k => (k i:ℂ)*w k)

def weighted (w : Plane → ℂ) (F : Symbol) : Symbol := fun t k => w k * F t k

structure Good (n : ℕ) (F : Symbol) : Prop where
  rapid : Rapid F
  smooth : ContDiff ℝ n (invert F)

variable {F G : Symbol} {n : ℕ} {w : Plane → ℂ}

theorem Monomial.rapid (hw : Monomial w) (hf : Rapid F) : Rapid (weighted w F) := by
  unfold weighted
  induction hw with
  | one => simpa only [one_mul] using hf
  | @mul w i _ ih =>
    simp only [mul_assoc]
    exact ih.coordinate i

namespace Good

theorem add (hf : Good n F) (hg : Good n G) : Good n (fun t k => F t k + G t k) := by
  refine ⟨hf.rapid.add hg.rapid,?_⟩
  have he : invert (fun t k => F t k + G t k) = fun z => invert F z + invert G z := by
    funext z
    simp only [invert,kernel,add_mul]
    exact integral_add (hf.rapid.integrable z) (hg.rapid.integrable z)
  rw [he]
  exact hf.smooth.add hg.smooth

theorem smul {g : ℝ → ℂ} {R : ℝ} (hg : ContDiff ℝ n g)
    (hr : ∀ t, ‖g t‖ ≤ R) (hf : Good n F) : Good n (fun t k => g t * F t k) := by
  refine ⟨hf.rapid.smul hg.continuous hr,?_⟩
  have he : invert (fun t k => g t * F t k) = fun z => g z.1 * invert F z := by
    funext z
    simp only [invert,kernel,mul_assoc,integral_const_mul]
  rw [he]
  exact (hg.comp contDiff_fst).mul hf.smooth

theorem const (r : ℂ) (hf : Good n F) : Good n (fun t k => r*F t k) :=
  hf.smul (R := ‖r‖) contDiff_const (fun _ => le_rfl)

theorem succ (hf : Rapid F) (hg : Good n G) (hs : ∀ i, Good n (coord i F))
    (hd : ∀ t k, HasDerivAt (fun u => F u k) (G t k) t) : Good (n+1) F := by
  refine ⟨hf,?_⟩
  rw [Nat.cast_succ]
  exact smooth_succ hg.smooth ((hs 0).const (-I)).smooth ((hs 1).const (-I)).smooth
    (partial_time hf hg.rapid hd) (partial_voltage hf) (partial_recovery hf)

end Good

theorem mean_weight (H : MomentFlow K b a ε D μ) (hf : Good n F) :
    Good n (fun t k => (↑(K*x (μ t)) : ℂ)*F t k) := by
  obtain ⟨M,hM⟩ := H.bound
  apply hf.smul (R := |K| *M)
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      ((H.smooth (Mode.coord 0)).of_le (by simp)))
  · intro t
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hM t) (abs_nonneg _)

theorem weighted_coord (i : Fin 2) :
    coord i (weighted w F) = weighted (fun k => (k i:ℂ)*w k) F := by
  funext t k
  simp only [coord,weighted,mul_assoc]

theorem weighted_time (H : MomentFlow K b a ε D μ) (h : Mode V) (hw : Monomial w)
    (ih : ∀ {V w}, Mode V → Monomial w → Good n (weighted w (coeff μ V))) :
    Good n (weighted w (timeOp K b a ε D μ V)) := by
  have ha := (ih (h.op K b a ε D 0) hw).add (mean_weight H (ih h.dv hw))
  have hb := (ih h ((hw.mul 0).mul 0)).const (-↑D)
  have hc := (((ih ((Mode.voltage K 0).mul h) (hw.mul 0)).add
    (mean_weight H (ih h (hw.mul 0)))).add ((ih h.dv (hw.mul 0)).const (2*↑D)))
  have hd := ih ((Mode.recovery b a ε).mul h) (hw.mul 1)
  convert (ha.add hb).add ((hc.add hd).const I) using 1
  funext t k
  unfold timeOp weighted
  ring

theorem good (H : MomentFlow K b a ε D μ) (h : Mode V) (hw : Monomial w)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hd : 0 < D) (n : ℕ) :
    Good n (weighted w (coeff μ V)) := by
  induction n generalizing V w with
  | zero =>
    have hr := hw.rapid (coeff_rapid H h hb he hd)
    exact ⟨hr,by simpa using hr.invert_cont⟩
  | succ n ih =>
    apply Good.succ (ih h hw).rapid (weighted_time H h hw ih)
    · intro i
      rw [weighted_coord]
      exact ih h (hw.mul i)
    · exact fun t k => (time_deriv H h t k).const_mul (w k)

theorem inverse_smooth (H : MomentFlow K b a ε D μ) (h : Mode V)
    (hb : b ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hd : 0 < D) :
    ContDiff ℝ ∞ (invert (coeff μ V)) := by
  rw [contDiff_infty]
  intro n
  have hw : weighted (fun _ => 1) (coeff μ V) = coeff μ V := by funext t k; simp [weighted]
  simpa only [hw] using (good H h .one hb he hd n).smooth

end KineticCanards.Transform
