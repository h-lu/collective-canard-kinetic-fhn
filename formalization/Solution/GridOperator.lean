module
public import Solution.GridLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The paired generator with one common noise and two independent deterministic time changes. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}


abbrev Duo := Plane × Plane
abbrev Env := ℝ × ℝ × ℝ
abbrev Setting := ℝ × Env × Env

def driftV (b r u v : ℝ) := r*u-r^2*b*v
def drift (K b r σ x j : ℝ) (p : Plane) :=
  point (driftU K σ x j (p 0) (r*p 1)) (driftV b r (p 0) (p 1))
def corrected (K b r σ : ℝ) (a : Env) (t : ℝ) (p : Plane) :=
  point (a.1*driftU K σ a.2.1 a.2.2 (p 0) (r*p 1)/
    max 1 (1+t^2*a.1*damp K σ a.2.1 (p 0))) (a.1*driftV b r (p 0) (p 1))
def noise (c : ℝ) := point (√(2*c)) 0

def envStep (K b r σ t : ℝ) (a : Env) :=
  move K b r σ a.2.1 a.2.2 (t^2*a.1)

def combined (K b r σ r' σ' : ℝ) (a : Setting) (p : Duo) :=
  (corrected K b r σ a.2.1 a.1 p.1, corrected K b r' σ' a.2.2 a.1 p.2)
def shocks (a : Setting) := (noise a.2.1.1,noise a.2.2.1)
def operator (K b r σ r' σ' : ℝ) (f : Duo → ℝ) (z : Setting × Duo) :=
  diff f z.2 (combined K b r σ r' σ' z.1 z.2) (shocks z.1) z.1.1

def pairStep (K b r σ r' σ' : ℝ) (a : Setting) (p : Duo) (z : ℝ) :=
  (envStep K b r σ a.1 a.2.1 p.1 z,envStep K b r' σ' a.1 a.2.2 p.2 z)

variable {r' σ' : ℝ}
theorem env_eq (hK : 128 ≤ K) {a : Env} (ha : 0 ≤ a.1) (ht : 0 ≤ t) (p : Plane) (z : ℝ) :
    envStep K b r σ t a p z =
      p+t • (t • corrected K b r σ a t p+z • noise a.1) := by
  have hd : 0 ≤ damp K σ a.2.1 (p 0) := by linarith [damp_ge hK σ a.2.1 (p 0)]
  have hh := mul_nonneg (mul_nonneg (sq_nonneg t) ha) hd
  have hn : 0 < 1+t^2*a.1*damp K σ a.2.1 (p 0) := by linarith
  have he : √(2*(t^2*a.1)) = t*√(2*a.1) := by
    rw [show 2*(t^2*a.1) = t^2*(2*a.1) by ring,sqrt_mul (sq_nonneg _),sqrt_sq ht]
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  case' refine_2 =>
    have heq : Fin.succ i = 1 := by fin_cases i; rfl
    rw [heq]
  all_goals
    simp only [envStep,move,point_zero,point_one,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
      corrected,noise,max_eq_right (le_add_of_nonneg_right hh),he,shiftU,driftU,shiftV,driftV]
  · ring
  field_simp
  ring

theorem pair_eq (hK : 128 ≤ K) {a : Setting}
    (ha : 0 ≤ a.2.1.1) (ha' : 0 ≤ a.2.2.1) (ht : 0 ≤ a.1) (p : Duo) (z : ℝ) :
    pairStep K b r σ r' σ' a p z =
      p+a.1 • (a.1 • combined K b r σ r' σ' a p+z • shocks a) := by
  unfold pairStep
  rw [env_eq hK ha ht,env_eq hK ha' ht]
  rfl

theorem pair_avg (hK : 128 ≤ K) {a : Setting} (ha : 0 ≤ a.2.1.1)
    (ha' : 0 ≤ a.2.2.1) (ht : 0 ≤ a.1) (X : Cloud Duo) {f : Duo → ℝ} (hf : Probe f) :
    (X.step (pairStep K b r σ r' σ' a)).avg f-X.avg f =
      a.1^2*X.avg (fun p => operator K b r σ r' σ' f (a,p)) := by
  rw [Cloud.avg_step,← Cloud.sub,← Cloud.mul]
  congr 1
  funext p
  rw [pair_eq hK ha ha' ht,pair_eq hK ha ha' ht,one_smul,neg_smul,one_smul,← sub_eq_add_neg]
  exact hf.identity _ _ _ _

variable [NormedAddCommGroup E]
open Moderate in
theorem corrected_bound (K b r σ : ℝ) {a : E → Env} {p : E → Plane} {u : E → ℝ}
    (ha : Moderate a) (hp : Moderate p) (hu : Moderate u) :
    Moderate (fun i => corrected K b r σ (a i) (u i) (p i)) := by
  have hx := ha.snd.fst
  have hj := ha.snd.snd
  have hv := hp.coord 0
  have hw := hp.coord 1
  have hd : Moderate (fun i => damp K σ (a i).2.1 (p i 0)) :=
    (((const (K-1)).add (hx.pow 2)).add (((const σ).mul hx).mul hv)).add
      (by simp only [div_eq_mul_inv]; exact (((const (σ^2)).mul (hv.pow 2)).mul (const _)))
  have hh := ha.fst.mul (((hd.neg.mul hv).sub hj).sub ((const r).mul hw))
  exact (hh.protect (((const 1).add (((hu.pow 2).mul ha.fst).mul hd)).cont)).plane
    (ha.fst.mul (((const r).mul hv).sub ((const (r^2*b)).mul hw)))

open Moderate in
theorem regular_operator (K b r σ r' σ' : ℝ) {f : Duo → ℝ} (hf : Probe f) :
    Moderate (operator K b r σ r' σ' f) := by
  have H := (identity (E := Setting × Duo))
  have hu := H.fst.snd.fst
  have hv := H.fst.snd.snd
  have ht := H.fst.fst
  have hc := (corrected_bound K b r σ hu H.snd.fst ht).pair
    (corrected_bound K b r' σ' hv H.snd.snd ht)
  have hn {a : Setting × Duo → Env} (ha : Moderate a) : Moderate (fun p => noise (a p).1) :=
    ((const 2).mul ha.fst).sqroot.plane (const _)
  exact hf.operator H.snd hc ((hn hu).pair (hn hv)) ht

end KineticCanards.Response
