module
public import Solution.GridSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Telescoping discrete slopes and differentiation of their limit on each closed piece. -/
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
variable {s t B a : ℝ} {f g : Index → ℝ} {F : ℝ → ℝ}

def Increment (f g : Index → ℝ) :=
  ∀ᶠ n in fine, ∀ k ≤ n, f (n,k+1)-f (n,k) = dt n*g (n,k)

def curve (f : Index → ℝ) (F : ℝ → ℝ) :=
  ∀ s ∈ seg, Tendsto (fun n => f (node n s)) fine (𝓝 (F s))

theorem step_bound {n i j : ℕ} (hi : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → |f (n,k+1)-f (n,k)| ≤ dt n*B) :
    |f (n,j)-f (n,i)| ≤ (time (n,j)-time (n,i))*B := by
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hu := ih (fun m hm hl => h m hm (by omega))
    have hv := h k hk (Nat.lt_succ_self _)
    rw [time_step]
    exact (abs_sub_le _ (f (n,k)) _).trans (by linarith)

theorem between {n i j : ℕ} (hi : i ≤ n+1) (hj : j ≤ n+1) {δ : ℝ}
    (hx : |time (n,i)-s| < δ) (hy : |time (n,j)-s| < δ)
    (he : ∀ k ≤ n, |time (n,k)-s| < δ → |f (n,k+1)-f (n,k)| ≤ dt n*B) :
    |f (n,j)-f (n,i)| ≤ |time (n,j)-time (n,i)| * B := by
  rw [abs_lt] at hx hy
  have aux (i j : ℕ) (h : i ≤ j) (hm : j ≤ n+1) (hu : -δ < time (n,i)-s)
      (hv : time (n,j)-s < δ) :
      |f (n,j)-f (n,i)| ≤ |time (n,j)-time (n,i)| * B := by
    rw [abs_of_nonneg (sub_nonneg.mpr (time_mono _ h))]
    refine step_bound h (fun k hk hl => he k (by omega) ?_)
    rw [abs_lt]
    have hp : time (n,i) ≤ time (n,k) := time_mono n hk
    have hq : time (n,k) ≤ time (n,j) := time_mono n hl.le
    constructor <;> linarith
  rcases le_total i j with hh|hh
  · exact aux _ _ hh hj hx.1 hy.2
  rw [abs_sub_comm,abs_sub_comm (time (n,j))]
  exact aux _ _ hh hi hy.1 hx.2

theorem Increment.lip (h : Increment f g) (hb : g =O[whole] fun _ => (1:ℝ)) :
    ∃ B > 0, ∀ᶠ n in fine, ∀ i ≤ n+1, ∀ j ≤ n+1,
      |f (n,j)-f (n,i)| ≤ |time (n,j)-time (n,i)| * B := by
  obtain ⟨B,hB,hh⟩ := hb.fixed_bound
  refine ⟨B,hB,?_⟩
  filter_upwards [h,across_iff.mp hh] with n hn hg
  have ht (k : ℕ) (hk : k ≤ n+1) : |time (n,k)-0| < 2 := by
    have hv := mem (p := (n,k)) hk
    rw [sub_zero,abs_of_nonneg hv.1]; linarith [hv.2]
  refine fun i hi j hj => between hi hj (ht i hi) (ht j hj) (fun k hk _ => ?_)
  rw [hn k hk,abs_mul,abs_of_pos (pos _)]
  exact mul_le_mul_of_nonneg_left (hg k (show k ≤ n+1 by omega)) (pos _).le

theorem Increment.moving (h : Increment f g) (hb : g =O[whole] fun _ => (1:ℝ))
    (hc : curve f F) (hs : s ∈ seg) : Tendsto f (along s) (𝓝 (F s)) := by
  have hf := mesh_fst s
  have hn := (node_time hs).comp hf
  obtain ⟨B,hB,h⟩ := h.lip hb
  have he := ((mesh_time s).sub hn).abs.mul_const B
  have h₀ : Tendsto (fun p : Index => f p-f (node p.1 s)) (along s) (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using! he)
    filter_upwards [hf.eventually h,whole_good.filter_mono (along_whole s)] with p hp hg
    exact hp _ (node_good _ hs) _ hg
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using! h₀.add ((hc s hs).comp hf)

theorem Increment.continuous (h : Increment f g) (hb : g =O[whole] fun _ => (1:ℝ))
    (hc : curve f F) : ContinuousOn F seg := by
  obtain ⟨B,hB,hu⟩ := h.lip hb
  apply LipschitzOnWith.continuousOn (K := ⟨B,hB.le⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq,mul_comm]
  apply le_of_tendsto_of_tendsto ((hc s hs).sub (hc t ht)).abs
    (((node_time hs).sub (node_time ht)).abs.mul_const B)
  exact hu.mono fun _ hi => hi _ (node_good _ ht) _ (node_good _ hs)

theorem Increment.derivative (h : Increment f g) (hc : curve f F) (hs : s ∈ middle)
    (hg : Tendsto g (along s) (𝓝 a)) : HasDerivAt F a s := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := along_iff.mp (hg.eventually (Metric.ball_mem_nhds a (half_pos he)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ),
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] with t hn ht ht'
  have hs' := Ioo_subset_Icc_self hs
  let y (p : Index) := f p-time p*a
  have hu (v : ℝ) (hv : v ∈ seg) :
      Tendsto (fun n => y (node n v)) fine (𝓝 (F v-v*a)) :=
    (hc v hv).sub ((node_time hv).mul_const _)
  have hb : |(F t-t*a)-(F s-s*a)| ≤ |t-s| * (ε/2) := by
    apply le_of_tendsto_of_tendsto ((hu t ht').sub (hu s hs')).abs
      (((node_time ht').sub (node_time hs')).abs.mul_const _)
    filter_upwards [h,hd,(node_time ht').eventually (Metric.isOpen_ball.mem_nhds ht),
      (node_time hs').eventually (Metric.ball_mem_nhds s hδ)] with n he hd ht hs
    rw [Real.dist_eq] at ht hs
    refine between (node_good n hs') (node_good n ht') hs ht ?_
    intro k hk ho
    have hv := hd _ (Nat.le_succ_of_le hk) ho
    rw [Real.dist_eq] at hv
    rw [show y (n,k+1)-y (n,k) = dt n*(g (n,k)-a) by
      unfold y; rw [time_step]; linarith [he k hk],abs_mul,abs_of_pos (pos _)]
    exact mul_le_mul_of_nonneg_left hv.le (pos _).le
  have ht0 : t-s ≠ 0 := sub_ne_zero.mpr hn
  rw [Real.dist_eq,slope_def_field,div_sub' ht0,abs_div,div_lt_iff₀ (abs_pos.mpr ht0)]
  convert! lt_of_le_of_lt hb (mul_lt_mul_of_pos_left (half_lt_self he) (abs_pos.mpr ht0)) using 1
  · congr 1; ring
  ring

end Mesh
end KineticCanards.Response
