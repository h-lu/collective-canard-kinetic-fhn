module
public import Solution.PairedMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact marginals up to a common starting depth and control of the joint laws. -/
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


theorem agree (K b : ℝ) (u v : Slice) (n : ℕ) :
    ∀ i ≤ origin u v n, ∀ k ≤ n+1,
      Agrees K b u v i (n,k) (joint K b u v i (n,k)) := by
  refine invariant _ (origin u v) _ n (P := fun i k => Agrees K b u v i (n,k))
    (init ..) ?_ (fun _ _ _ _ _ h => agree_step K b u v h)
  intro i hi X hx
  unfold origin at hi
  constructor
  · intro f
    rw [hx.left,u.join K b (by omega : i+u.skip < n)]
  intro f
  rw [hx.right,v.join K b (by omega : i+v.skip < n)]

theorem reaches (u v : Slice) (i : ℕ) : ∀ᶠ n in fine, i ≤ origin u v n := by
  filter_upwards [refining.eventually (eventually_ge_atTop (i+u.skip+v.skip))] with n hn
  change i+u.skip+v.skip ≤ n at hn
  unfold origin; omega

theorem eventually_agree (K b : ℝ) (u v : Slice) (i : ℕ) : ∀ᶠ m in whole,
    Agrees K b u v i m (joint K b u v i m) :=
  across_iff.mpr ((reaches u v i).mono fun n hi => agree K b u v n i hi)

theorem control (P : Params K b) (H : u.path.Valid) (G : v.path.Valid) (i : ℕ) :
    Controlled whole (joint K b u v i) := by
  apply Controlled.pair
  · intro n
    obtain ⟨C,hc,he⟩ := u.control P H i n
    refine ⟨C,hc,?_⟩
    filter_upwards [he,eventually_agree K b u v i] with m hm ha
    rw [Cloud.avg_push,ha.left (fun p => growth p^n)]
    exact hm
  intro n
  obtain ⟨C,hc,he⟩ := v.control P G i n
  refine ⟨C,hc,?_⟩
  filter_upwards [he,eventually_agree K b u v i] with m hm ha
  rw [Cloud.avg_push,ha.right (fun p => growth p^n)]
  exact hm

theorem param (K b : ℝ) (H : u.path.Valid) (i : ℕ) :
    ∃ M ≥ 1, ∀ᶠ m in whole, ‖u.env K b i m‖ ≤ M := by
  have hv := H.offset u.skip
  obtain ⟨C,hc,he⟩ := hv.upper
  obtain ⟨D,hd,hf⟩ := hv.bound
  refine ⟨max C (max D 1),le_max_of_le_right (le_max_right _ _),?_⟩
  filter_upwards [whole_mem] with m hm
  rw [Prod.norm_def _]
  apply max_le_max (he i _ hm)
  rw [Prod.norm_def _]
  exact max_le_max (hf i _ hm) (sat_bound _)

theorem array (P : Params K b) (H : u.path.Valid) (G : v.path.Valid) (i : ℕ) :
    ArrayLaw (joint K b u v i) (setting K b u v i)
      (operator K b u.input.r u.input.σ v.input.r v.input.σ) := by
  refine ⟨control P H G i,?_,fun f hf => regular_operator _ _ _ _ _ _ hf,fun f hf => ?_⟩
  · obtain ⟨A,ha,hA⟩ := param K b H i
    obtain ⟨B,hb,hB⟩ := param K b G i
    refine ⟨max 1 (max A B),le_max_of_le_left zero_le_one,?_⟩
    filter_upwards [hA,hB,whole_fst.eventually (Mesh.zero.eventually (ge_mem_nhds zero_lt_one))]
      with m h₁ h₂ ht
    rw [setting,Prod.norm_def,Prod.norm_def]
    exact max_le_max ((Real.norm_of_nonneg (sqrt_nonneg _)).trans_le (sqrt_le_one.mpr ht))
      (max_le_max h₁ h₂)
  exact Eventually.of_forall fun n k hk => by
    have ht := Mesh.mem (p := (n,k)) (Nat.le_succ_of_le hk)
    have hu := (H.offset u.skip).pos i _ ht
    have hv := (G.offset v.skip).pos i _ ht
    have he := pair_avg (b := b) (r := u.input.r) (σ := u.input.σ) (r' := v.input.r)
      (σ' := v.input.σ) P.strong (a := setting K b u v i (n,k))
      hu.le hv.le (sqrt_nonneg _) (joint K b u v i (n,k)) hf
    rw [show (setting K b u v i (n,k)).1^2 = dt n from sq_sqrt (Mesh.pos n).le] at he
    exact he

end Pair
end KineticCanards.Response
