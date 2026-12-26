module
public import Solution.HistoryEscape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Passing from a scalar variance return and a fitted drift to the
inverse problem. The coefficient at index one, never at index zero,
carries the principal variation. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace KineticCanards.History

variable {m Q T τ : Seq → ℝ} {d A E r L : ℝ} {x y : Seq}

def Osc (d : ℝ) (f : Seq → ℝ) (L : ℝ) :=
  ∀ ⦃x y r⦄, Box d x → Box d y → Near r x y → |f x - f y| ≤ L*r

theorem Osc.restrict {f : Seq → ℝ} {d' : ℝ} (h : Osc d f E) (hd : d' ≤ d) :
    Osc d' f E :=
  fun _ _ _ hx hy => h (fun i => (hx i).trans hd) (fun i => (hy i).trans hd)

def defect (T Q τ : Seq → ℝ) (x : Seq) :=
  T x - Q x * T (drop 1 x) - (1-Q x)*τ x

def profile (Q τ : Seq → ℝ) (x : Seq) := (1-Q x)*(τ x - τ 0)

def discrepancy (m T : Seq → ℝ) (x : Seq) := m x - T x - (m 0 - T 0)

theorem return_id (m Q T τ : Seq → ℝ) (x : Seq) :
    residual m Q x = profile Q τ x + (defect T Q τ x - defect T Q τ 0) +
      (Q x - Q 0)*(T 0 - τ 0) + discrepancy m T x - Q x*discrepancy m T (drop 1 x) := by
  simp only [residual,defect,profile,discrepancy,drop_origin]
  ring

theorem return_estimate (hQ : ∀ x, Box d x → |Q x| ≤ 1)
    (hL : 0 ≤ L) (hQ' : Osc d Q L) (hd : d ∈ Ioc (0:ℝ) 1)
    (h₀ : |T 0 - τ 0| ≤ E) (he : Osc d (defect T Q τ) E)
    (hρ : Osc d (discrepancy m T) E) :
    Osc d (fun x => residual m Q x - profile Q τ x) ((3+2*L)*E) := by
  have hE := (abs_nonneg _).trans h₀
  intro x y r hx hy hxy
  have hb : |discrepancy m T (drop 1 y)| ≤ E := by
    have hh := hρ (hy.drop_any 1) (Box.zero hd.1.le) (hy.drop_any 1).near_zero
    simpa [discrepancy] using hh.trans (mul_le_of_le_one_right hE hd.2)
  have H₁ := hQ' hx hy hxy
  have bound (w : ℝ) (hw : |w| ≤ E) : |(Q x-Q y)*w| ≤ L*E*r := by
    rw [abs_mul,mul_right_comm L]
    exact mul_le_mul H₁ hw (abs_nonneg _) (mul_nonneg hL hxy.nonneg)
  have H₂ : |Q x * (discrepancy m T (drop 1 x) - discrepancy m T (drop 1 y))| ≤ E*r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hQ x hx)).trans
      (hρ (hx.drop_any 1) (hy.drop_any 1) (hxy.drop_any 1))
  dsimp only
  rw [return_id,return_id]
  have ha := abs_le.mp (bound _ hb)
  have hh := abs_le.mp (bound _ h₀)
  have hi := abs_le.mp H₂
  have hj := abs_le.mp (he hx hy hxy)
  have hk := abs_le.mp (hρ hx hy hxy)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem invertible (hd : d ∈ Ioc (0:ℝ) 1) (ha : 0 < A)
    (hm : ∃ C, ∀ x, Box d x → |m x - m 0| ≤ C)
    (hmem : ∃ c ∈ Ico (0:ℝ) 1, ∀ x, Box d x → |Q x| ≤ c)
    (hL : 0 ≤ L) (hQ' : Osc d Q L) (h₀ : |T 0 - τ 0| ≤ E) (he : Osc d (defect T Q τ) E)
    (hρ : Osc d (discrepancy m T) E) (hE : 4*((3+2*L)*E) ≤ A)
    (hs : Osc d (fun x => profile Q τ x + A*x 1) (A/4)) :
    Invertible m Q d A := by
  refine ⟨hd.1,ha,hm,hmem,?_⟩
  intro x y r hx hy hxy
  obtain ⟨c,hc,hq⟩ := hmem
  have hi := abs_le.mp (return_estimate (fun z hz => (hq z hz).trans hc.2.le)
    hL hQ' hd h₀ he hρ hx hy hxy)
  have hj := abs_le.mp (hs hx hy hxy)
  have hk := mul_le_mul_of_nonneg_right hE hxy.nonneg
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end KineticCanards.History
