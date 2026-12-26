module
public import Solution.NiceTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Derivatives of the equilibrium reference, with the observable held fixed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Tests
variable {X Y : ι → Slice} {φ ψ : ι → ℝ → ℝ} {f g : ℝ → ℝ}
variable {A B C : ι → Action} {d e w z : ι → ℝ}

namespace Reference
open Poisson
variable {H G : ((ℝ × ℝ) × ℝ) → ℝ} {p v : ℝ × ℝ}


def apply (K : ℝ) (H : TestFn) (p : Base) (f : ℝ → ℝ) :=
  Poisson.E K (fun y => H y*static f y) p
def score (K : ℝ) (v : Base) := paramDir v (potential K)
def diff (K : ℝ) (v : Base) (H : TestFn) :=
  fun y => Poisson.adjust K v H y - Poisson.E K (score K v) y.1 * H y

def law (K : ℝ) (p : Base) (f : ℝ → ℝ) := Poisson.E K (static f) p
def dx (K : ℝ) (p : Base) := apply K (diff K (0,1) (fun _ => 1)) p
def dxx (K : ℝ) (p : Base) := apply K (diff K (0,1) (diff K (0,1) (fun _ => 1))) p

theorem regular_diff (hK : 128 ≤ K) (v : Base) (h : Regular H) : Regular (diff K v H) :=
  (regular_adjust hK h v).sub ((regular_param (E_smooth hK ((regular_potential hK).par v))).mul h)

theorem acts (hK : 128 ≤ K) (h : Regular H) (p : Base) : Acts (apply K H p) := by
  refine ⟨?_,?_⟩
  · intro f g hf hg
    exact (E_congr K (fun u => mul_add (H (p,u)) (static f (p,u)) (static g (p,u)))).trans
      (E_add hK (h.mul hf.regular) (h.mul hg.regular) _)
  intro r f hf
  exact (E_congr K (fun u => mul_left_comm (H (p,u)) r (static f (p,u)))).trans (E_mul K p r)

theorem law_eq (K : ℝ) : law K = apply K (fun _ => 1) := by
  ext p f
  simp only [apply,one_mul,law]

theorem law_acts (hK : 128 ≤ K) (p : Base) : Acts (law K p) :=
  ⟨fun hf hg => E_add hK hf.regular hg.regular p,fun r _ _ => E_mul K p r⟩

theorem law_const (hK : 128 ≤ K) (p : Base) (c : ℝ) :
    law K p (fun _ => c) = c := const_mean hK p c

theorem law_generator (hK : 128 ≤ K) (p : Base) (hf : Nice f) :
    law K p (oper (fun u => Poisson.A K (p,u)) f) = 0 := by
  have h := ibp hK hf.slope.regular p
  rw [hf.slope.static_volt,← E_add hK hf.slope.slope.regular ((regular_A hK).mul hf.slope.regular)] at h
  exact (E_congr K (fun _ => rfl)).trans h

theorem Z_deriv (hK : 128 ≤ K) {q : ℝ → Base} (hq : ∀ t, HasDerivAt q v t) (x : ℝ) :
    HasDerivAt (fun t => Z K (q t)) (raw K univ (score K v) (q x)) x := by
  have he := raw_deriv hK (Nice.const 1).regular univ hq x
  have hv : Poisson.adjust K v (static (fun _ => 1)) = score K v := by
    funext y; rw [Poisson.adjust,(Nice.const 1).static_par,static,zero_add,one_mul]; rfl
  rw [hv] at he
  simpa only [raw,Measure.restrict_univ,Poisson.weight,static,one_mul,Z_eq] using he

theorem derivative (hK : 128 ≤ K) (h : Regular H) (hf : Nice f)
    {q : ℝ → Base} (hq : ∀ t, HasDerivAt q v t) (x : ℝ) :
    HasDerivAt (fun t => apply K H (q t) f) (apply K (diff K v H) (q x) f) x := by
  have hh := h.mul hf.regular
  have hs := raw_deriv hK hh univ hq x
  have hz := Z_deriv hK hq x
  have hv : Poisson.adjust K v (fun y => H y*static f y) =
      fun y => Poisson.adjust K v H y * static f y := by
    funext y
    simp only [Poisson.adjust,paramDir,dir_mul h.smooth hf.static_smooth,
      show δ (v,0) (static f) = _ from hf.static_par v]
    ring
  rw [hv] at hs
  refine (hs.div hz (Z_pos hK _).ne').congr_deriv ?_
  have he : apply K (diff K v H) (q x) f =
      Poisson.E K (fun y => Poisson.adjust K v H y * static f y -
        Poisson.E K (score K v) (q x)*(H y*static f y)) (q x) := by
    apply E_congr
    intro u
    unfold diff; dsimp only; ring
  rw [he,E_sub hK ((regular_adjust hK h v).mul hf.regular)
    ((constant _).mul hh),E_mul]
  unfold Poisson.E
  have hp := Z_pos hK (q x)
  field_simp

end Reference
end KineticCanards.Response
