module
public import Solution.PairLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The limiting generator for simultaneous observations of two centered paths. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

open Mesh
namespace Pair
variable {u v : Slice} {i : ℕ}


def vector (K b : ℝ) (u : Slice) (i : ℕ) (t : ℝ) (p : Plane) :=
  (u.input.c i t) • drift K b u.input.r u.input.σ (u.input.x i t)
    (feedbackLaw u.input.σ (u.input.x i t) (u.law K b i t)) p
def flux (K b : ℝ) (u v : Slice) (i : ℕ) (t : ℝ) (f : Duo → ℝ) (z : Duo) :=
  gen f z (vector K b u i t z.1,vector K b v i t z.2)
    (noise (u.input.c i t),noise (v.input.c i t))

theorem correct (K b : ℝ) (u : Slice) (i : ℕ) (t : ℝ) (p : Plane) :
    corrected K b u.input.r u.input.σ (u.actual K b i t) 0 p = vector K b u i t p := by
  ext j
  rcases (show j = 0 ∨ j = 1 by omega) with hj|hj <;> subst j <;>
    simp [corrected,vector,drift,Slice.actual]

theorem flux_eq (K b : ℝ) (u v : Slice) (i : ℕ) (t : ℝ) (f : Duo → ℝ) (p : Duo) :
    operator K b u.input.r u.input.σ v.input.r v.input.σ f
      ((0,u.actual K b i t,v.actual K b i t),p) = flux K b u v i t f p := by
  unfold operator combined shocks flux
  simp only [diff_zero,correct]
  rfl

theorem identity (P : Params K b) (H : u.path.Valid) (G : v.path.Valid) (i : ℕ)
    {f : Duo → ℝ} (hf : Probe f) :
    Runs (fun _ => 1) (fun t => mean (law K b u v i t) f)
      (fun t => mean (law K b u v i t) (flux K b u v i t f)) := by
  have he := array P H G i
  refine ⟨he.cont hf,fun t ht => ?_⟩
  rw [one_mul]
  have hh := he.deriv ht (setting_limit P H G i (Ioo_subset_Icc_self ht)) hf
  simp only [flux_eq] at hh
  exact hh

theorem full (P : Params K b) (H : u.path.Valid) (G : v.path.Valid) (i : ℕ) (ht : t ∈ seg) :
    Full (law K b u v i t) := (array P H G i).full ht

end Pair

structure Costs (r : ℝ) (μ : ProbabilityMeasure Plane) : Prop where
  full : Full μ
  U : Integrable uCost μ.toMeasure ∧ mean μ uCost ≤ budget
  V : Integrable (vCost r) μ.toMeasure ∧ mean μ (vCost r) ≤ budget

theorem Slice.costs (P : Params K b) {u : Slice} (H : u.path.Valid) (i : ℕ) (ht : t ∈ seg) :
    Costs u.input.r (u.law K b i t) := by
  have hs := ((node_along ht).mono_right (along_whole t)).eventually (u.safe P H i)
  have h := u.fixed P H i ht
  refine ⟨(Safe.control H.small.1 hs).full h,weak_lower h ?_ ?_ ?_,weak_lower h ?_ ?_ ?_⟩
  · unfold uCost; fun_prop
  · exact fun _ => (cosh_pos _).le
  · exact hs.mono fun _ h => ⟨Cloud.integrable _ _,(Cloud.expect _ _).trans_le h.U⟩
  · unfold vCost; fun_prop
  · exact fun _ => (cosh_pos _).le
  exact hs.mono fun _ h => ⟨Cloud.integrable _ _,(Cloud.expect _ _).trans_le h.V⟩

theorem Slice.frozen (P : Params K b) {u : Slice} (H : u.path.Valid) (hr : u.input.r = 0)
    (i : ℕ) (ht : t ∈ seg) : mean (u.law K b i t) (fun p => (p 1)^2) = 0 := by
  have hh := ((node_along ht).mono_right (along_whole t)).eventually (u.safe P H i)
  have hf := ((Moderate.identity (E := Plane)).coord 1).pow 2
  have hm := (Safe.control H.small.1 hh).test (u.fixed P H i ht) hf.cont hf.poly
  apply tendsto_nhds_unique hm
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [refining.eventually (eventually_ge_atTop (i+u.skip))] with n hn
  have hs := invariant (u.path.update K b) id (fun _ => Cloud.pure 0) n
    (P := fun _ _ X => X.avg (fun p => p 1^2) = 0) (by simp [Cloud.avg])
    (fun _ _ _ he => he) (by
      intro a _ k _ X he
      have hr' : u.path.r = 0 := hr
      simpa only [Path.update,Cloud.avg_step,envStep,move,point_one,shiftV,hr',
        zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,mul_zero,add_zero,add_self_div_two] using! he)
  exact (hs _ hn _ (node_good n ht)).symm

end KineticCanards.Response
