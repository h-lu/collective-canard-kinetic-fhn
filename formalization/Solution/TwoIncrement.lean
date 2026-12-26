module
public import Solution.TwoTimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform mean-square estimates between two grid nodes. -/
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
namespace Two
variable {u : Slice} {i n j k : ℕ} {s : ℝ}

variable {f : Duo → ℝ}
theorem uniform (P : Params K b) (H : u.path.Valid) (i : ℕ) (hf : Probe f) :
    ∃ B > 0, ∀ᶠ n in fine, ∀ k ≤ n+1, ∀ j : ℕ,
      |(chain K b u i n j k).avg (fun z =>
        operator K b u.input.r u.input.σ u.input.r u.input.σ f (setting K b u i (n,k),z))| ≤ B := by
  obtain ⟨A,ha,hA⟩ := Pair.param K b H i
  have hm : ∀ᶠ m in whole, ‖setting K b u i m‖ ≤ A := by
    filter_upwards [hA,whole_fst.eventually (Mesh.zero.eventually (ge_mem_nhds zero_lt_one))]
      with m h₁ ht
    rw [setting,Prod.norm_def,Prod.norm_def,norm_zero]
    exact max_le (((Real.norm_of_nonneg (sqrt_nonneg _)).trans_le (sqrt_le_one.mpr ht)).trans ha)
      (max_le (zero_le_one.trans ha) h₁)
  obtain ⟨a,C,hc,hh⟩ := (regular_operator K b u.input.r u.input.σ
    u.input.r u.input.σ hf).local_bound (zero_le_one.trans ha)
  obtain ⟨B,hb,h⟩ := control P H i a
  refine ⟨C*B+1,by positivity,?_⟩
  filter_upwards [across_iff.mp hm,across_iff.mp (across_iff.mp h)] with n hn hg
  intro k hk j
  have h' := hg k hk j trivial
  refine ((chain K b u i n j k).abs _).trans
    (((chain K b u i n j k).mono (hh _ (hn k hk))).trans ?_)
  rw [Cloud.mul]
  exact (mul_le_mul_of_nonneg_left h' hc).trans (le_add_of_nonneg_right zero_le_one)

theorem estimate (P : Params K b) (H : u.path.Valid) (i : ℕ)
    (hf : Probe f) (hz : ∀ p, f (p,p) = 0) :
    ∃ B > 0, ∀ᶠ n in fine, ∀ j k : ℕ, j ≤ k → k ≤ n+1 →
      (chain K b u i n j k).avg f ≤ (time (n,k)-time (n,j))*B := by
  obtain ⟨B,hb,h⟩ := uniform P H i hf
  refine ⟨B,hb,?_⟩
  filter_upwards [h] with n hn
  intro j k hj hk
  have he : (chain K b u i n j j).avg f = 0 := by
    rw [diag _ _ _ _ _ le_rfl,diagonal,Cloud.avg_push]
    simp only [hz,Cloud.const]
  suffices |(chain K b u i n j k).avg f-(chain K b u i n j j).avg f| ≤
      (time (n,k)-time (n,j))*B by
    rw [he,sub_zero] at this
    exact (le_abs_self _).trans this
  apply step_bound (f := fun m => (chain K b u i m.1 j m.2).avg f) hj
  intro a hja hak
  have hau : a ≤ n+1 := hak.le.trans hk
  have ht := Mesh.mem (p := (n,a)) hau
  have hv := (H.offset u.skip).pos i _ ht
  have hh := pair_avg (b := b) (r := u.input.r) (σ := u.input.σ) (r' := u.input.r)
    (σ' := u.input.σ) P.strong (a := setting K b u i (n,a))
    le_rfl hv.le (sqrt_nonneg _) (chain K b u i n j a) hf
  rw [show (setting K b u i (n,a)).1^2 = dt n from sq_sqrt (Mesh.pos n).le] at hh
  rw [chain,ite_eq_right (not_lt.mpr hja),hh,abs_mul,abs_of_pos (Mesh.pos n)]
  exact mul_le_mul_of_nonneg_left (hn a hau j) (Mesh.pos n).le

def gap (a : Fin 2) (p : Duo) := (p.1 a-p.2 a)^2

theorem probe (a : Fin 2) : Probe (gap a) := by
  have h := Probe.linear (axis a)
  exact ((h.comp (ContinuousLinearMap.fst ℝ Plane Plane)).sub
    (h.comp (ContinuousLinearMap.snd ℝ Plane Plane))).pow 2

end Two
end KineticCanards.Response
