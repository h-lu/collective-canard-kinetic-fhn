module
public import Solution.GridTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Moving grid points and uniform estimates near any fixed position. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Response
open Passage Speed
variable {K b r σ x h u v z j q t : ℝ}

variable {E F G ι κ : Type*} {l : Filter ι} {k : Filter κ}

namespace Mesh
abbrev Index := ℕ × ℕ
def ultra := Ultrafilter.of (atTop : Filter ℕ)
def fine : Filter ℕ := ultra
instance : fine.NeBot := inferInstanceAs (NeBot (ultra : Filter ℕ))
theorem refining : Tendsto id fine atTop := Ultrafilter.of_le _

def dt (n : ℕ) := 1/((n:ℝ)+1)
def time (p : Index) := (p.2:ℝ)*dt p.1
def node (n : ℕ) (s : ℝ) : Index := (n,⌊((n:ℝ)+1)*s⌋₊)
def good (p : Index) := p.2 ≤ p.1+1
def along (s : ℝ) := comap Prod.fst fine ⊓ comap time (𝓝 s) ⊓ 𝓟 {p | good p}
def whole := across fine (fun n => Iic (n+1))

theorem pos (n : ℕ) : 0 < dt n := by unfold dt; positivity
theorem zero : Tendsto dt fine (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) fine atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp refining)
  unfold dt
  simp only [one_div]; exact tendsto_inv_atTop_zero.comp ht

@[simp] theorem time_zero (n : ℕ) : time (n,0) = 0 := by simp [time]
@[simp] theorem time_one (n : ℕ) : time (n,n+1) = 1 := by simp [time,dt]; field_simp
@[simp] theorem node_zero (n : ℕ) : node n 0 = (n,0) := by simp [node]
@[simp] theorem node_one (n : ℕ) : node n 1 = (n,n+1) := by
  simp only [node,mul_one,← Nat.cast_add_one,Nat.floor_natCast]

theorem time_step (n k : ℕ) : time (n,k+1) = time (n,k)+dt n := by
  simp [time,add_mul]

theorem time_mono (n : ℕ) : Monotone (fun k => time (n,k)) := by
  intro a b h
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (pos _).le

theorem mem {p : Index} (hp : good p) : time p ∈ seg :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (pos _).le,(time_mono p.1 hp).trans_eq (time_one _)⟩

variable {s : ℝ}
theorem node_good (n : ℕ) (hs : s ∈ seg) : good (node n s) := by
  have h₁ : ((n:ℝ)+1)*s ≤ ((n+1:ℕ):ℝ) := by push_cast; nlinarith [hs.2]
  simpa only [Nat.floor_natCast] using! Nat.floor_mono h₁

theorem node_close (n : ℕ) (hs : s ∈ seg) : |time (node n s)-s| ≤ dt n := by
  have he := hs.1
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hu := Nat.floor_le (show 0 ≤ ((n:ℝ)+1)*s by positivity)
  have hl := Nat.lt_floor_add_one (((n:ℝ)+1)*s)
  simp only [node,time,dt,abs_le]
  constructor <;> field_simp <;> linarith

theorem node_time (hs : s ∈ seg) : Tendsto (fun n => time (node n s)) fine (𝓝 s) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [zero.eventually (gt_mem_nhds he)] with n hn
  rw [Real.dist_eq]
  exact (node_close n hs).trans_lt hn

theorem node_along (hs : s ∈ seg) : Tendsto (fun n => node n s) fine (along s) :=
  tendsto_inf.mpr ⟨tendsto_inf.mpr ⟨tendsto_comap_iff.mpr tendsto_id,
    tendsto_comap_iff.mpr (node_time hs)⟩,tendsto_principal.mpr (Eventually.of_forall fun n =>
      node_good n hs)⟩

theorem along_whole (s : ℝ) : along s ≤ whole :=
  inf_le_inf (inf_le_left) le_rfl

theorem mesh_fst (s : ℝ) : Tendsto Prod.fst (along s) fine :=
  (across_fst _ _).mono_left (along_whole s)

theorem mesh_time (s : ℝ) : Tendsto time (along s) (𝓝 s) :=
  tendsto_comap.mono_left (inf_le_of_left_le inf_le_right)

theorem whole_good : ∀ᶠ p in whole, good p := across_mem _ _
theorem whole_mem : ∀ᶠ p in whole, time p ∈ seg := whole_good.mono fun _ => mem
theorem whole_fst : Tendsto Prod.fst whole fine := across_fst _ _

theorem along_iff {P : Index → Prop} :
    (∀ᶠ p in along s, P p) ↔ ∃ δ > 0, ∀ᶠ n in fine, ∀ k ≤ n+1, |time (n,k)-s| < δ → P (n,k) := by
  rw [along,eventually_inf_principal]
  constructor
  · intro hh
    obtain ⟨a,ha,b,hb,he⟩ := mem_inf_iff.mp hh
    obtain ⟨u,hu,hu'⟩ := mem_comap.mp ha
    obtain ⟨v,hv,hv'⟩ := mem_comap.mp hb
    obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hv
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hu] with n hn
    intro k hk ht
    have h : (n,k) ∈ a ∩ b := ⟨hu' hn,hv' (hs (by rwa [Metric.mem_ball,Real.dist_eq]))⟩
    rw [← he] at h
    exact h hk
  rintro ⟨δ,hδ,hh⟩
  have h₁ : Tendsto Prod.fst (comap Prod.fst fine ⊓ comap time (𝓝 s)) fine :=
    tendsto_comap.mono_left inf_le_left
  have h₂ : Tendsto time (comap Prod.fst fine ⊓ comap time (𝓝 s)) (𝓝 s) :=
    tendsto_comap.mono_left inf_le_right
  filter_upwards [h₁.eventually hh,h₂.eventually (Metric.ball_mem_nhds s hδ)] with p hp ht
  rw [Real.dist_eq] at ht
  exact fun h => hp _ h ht

end Mesh
end KineticCanards.Response
