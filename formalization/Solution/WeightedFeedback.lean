module
public import Solution.CenteredHierarchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Absorbing a small scalar feedback after propagation over the entire past. -/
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

variable {M N P Q : Zone ι → Action} {W : Zone ι → ℝ} {p : Zone ι}


variable {g₀ : Zone ι → ℝ} {a : ι → ℝ}
def FinitePast (l : Filter ι) (g : Zone ι → ℝ) := ∃ e : ι → ℝ, g =O[zone l] lift e

theorem FinitePast.bounded (H : FinitePast l g₀) :
    ∀ᶠ y in l, ∃ M ≥ 0, ∀ i, ∀ t ∈ seg, |g₀ (y,i,t)| ≤ M := by
  obtain ⟨d,hd⟩ := H
  obtain ⟨C,hc,he⟩ := hd.exists_pos
  exact (zone_iff.mp he.bound).mono fun y hy => ⟨C*|d y|,by positivity,hy⟩

theorem FinitePast.of_bound (H : g₀ =O[zone l] fun _ => (1:ℝ)) : FinitePast l g₀ :=
  ⟨fun _ => 1,H⟩

theorem FinitePast.sub {g₁ : Zone ι → ℝ} (H : FinitePast l g₀) (G : FinitePast l g₁) :
    FinitePast l (fun p => g₀ p-g₁ p) := by
  obtain ⟨d,hd⟩ := H
  obtain ⟨e,he⟩ := G
  refine ⟨fun y => |d y|+|e y|,(hd.trans (IsBigO.by_abs ?_)).sub (he.trans (IsBigO.by_abs ?_))⟩
  · exact Eventually.of_forall fun _ => le_add_of_nonneg_right (abs_nonneg _)
  exact Eventually.of_forall fun _ => le_add_of_nonneg_left (abs_nonneg _)

theorem Weighted.control (H : Weighted l X W) (hg : FinitePast l g₀)
    (ha : Tendsto a l (𝓝 0))
    (h : ∀ e : ι → ℝ, d =O[l] e →
      (fun p => lift a p*g₀ p) =O[zone l] (fun p => W p*lift e p) →
      g₀ =O[zone l] (fun p => W p*lift e p)) :
    g₀ =O[zone l] fun p => W p*lift d p := by
  let f (y : ι) : Signal ℝ := fun i t => |g₀ (y,i,t)|/W (y,i,t)
  let S (y : ι) := high (f y)
  have hb : ∀ᶠ y in l, 0 ≤ S y ∧ ∀ i, ∀ t ∈ seg, |g₀ (y,i,t)| ≤ S y*W (y,i,t) := by
    filter_upwards [H,hg.bounded] with y hy hh
    obtain ⟨M,_,hf⟩ := hh
    obtain ⟨m,hm,hw⟩ := hy.long
    have hs : BoundedAbove (f y) := by
      refine ⟨M/m,fun i t ht => ?_⟩
      exact (div_le_div_of_nonneg_left (abs_nonneg _) hm (hw i t ht)).trans
        (div_le_div_of_nonneg_right (hf i t ht) hm.le)
    have hp (i : ℕ) (t : ℝ) (ht : t ∈ seg) : 0 < W (y,i,t) := hy.pos _ ht
    refine ⟨(div_nonneg (abs_nonneg _) (hp 0 0 (by simp)).le).trans (hs.le 0 (by simp)),?_⟩
    exact fun i t ht => (div_le_iff₀ (hp i t ht)).mp (hs.le i ht)
  let B (y : ι) := |d y|+|a y| *S y
  have hg' : g₀ =O[zone l] (fun p => W p*lift B p) := by
    apply h
    · exact IsBigO.by_abs (hb.mono fun _ hy => le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hy.1))
    apply IsBigO.by_abs
    filter_upwards [(initial l).eventually hb,here l,H.pos] with p hp ht hw
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (hp.2 _ _ ht) (abs_nonneg _)).trans
    unfold B lift
    rw [← mul_assoc,mul_comm _ (W p)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hw.le
  have ht : ∀ᶠ p in zone l, 0 ≤ W p*lift B p :=
    (H.pos.and ((initial l).eventually hb)).mono fun p hp => mul_nonneg hp.1.le
      (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hp.2.1))
  obtain ⟨C,hc,hu⟩ := hg'.positive_bound ht
  have he := (ha.abs.const_mul C).eventually (ge_mem_nhds (by norm_num : C*|(0:ℝ)| < 1/2))
  apply isBigO_iff.mpr
  refine ⟨2*C,?_⟩
  filter_upwards [(initial l).eventually (zone_iff.mp hu),(initial l).eventually he,
    (initial l).eventually H,(initial l).eventually hb,here l] with p hp hq hw hs ht
  have hl : S p.1 ≤ C*B p.1 := by
    refine high_le (fun i t ht => (div_le_iff₀ (hw.pos i ht)).mpr ?_)
    exact (hp i t ht).trans_eq (by unfold series lift; dsimp; ring)
  unfold B at hl
  have hh : S p.1 ≤ 2*C*|d p.1| := by linarith [mul_le_mul_of_nonneg_right hq hs.1]
  have hp : 0 < W p := hw.pos _ ht
  change |g₀ p| ≤ 2*C*‖W p*lift d p‖
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp]
  exact (hs.2 _ _ ht).trans ((mul_le_mul_of_nonneg_right hh hp.le).trans_eq (by unfold lift; ring))

end KineticCanards.Response
