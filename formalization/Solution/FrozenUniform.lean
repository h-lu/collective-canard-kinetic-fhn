module
public import Solution.FrozenAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform bounds for frozen expectations and directional derivatives on compact parameter sets. -/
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


theorem uniform (hK : 128 ≤ K) (h : Regular H) {s : Set (ℝ → ℝ)} (hs : Box s)
    {S : Set Base} (hS : IsCompact S) :
    ∃ M > 0, ∀ p ∈ S, ∀ f ∈ s, |apply K H p f| ≤ M := by
  obtain ⟨m,C,hc,h₁⟩ := h.growth S hS
  obtain ⟨n,D,hd,h₂⟩ := Bundle.poly hs
  let F := fun y : Point => (C*D)*(2+coord y^2)^(m+n)
  have hF : Regular F :=
    (constant _).mul (((constant _).add (regular_coord.pow 2)).pow _)
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (E_smooth hK hF).continuous.continuousOn
  refine ⟨|M|+1,by positivity,fun p hp f hf => ?_⟩
  let G := fun y : Point => H y*static f y
  have hG : Regular G := h.mul (hs.nice hf).regular
  have he (u : ℝ) : |G (p,u)| ≤ F (p,u) := by
    have hu : 1+|u| ≤ 2+u^2 := by nlinarith [sq_nonneg (|u|-1),sq_abs u]
    refine (abs_mul ..).trans_le ((mul_le_mul (h₁ p hp u) (h₂ ⟨f,hf⟩ u)
      (abs_nonneg _) (by positivity)).trans ?_)
    rw [mul_mul_mul_comm,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
  have hl := E_nonneg (F := fun y => F y+G y) (p := p) hK
    (fun u => by linarith [(abs_le.mp (he u)).1])
  have hu := E_nonneg (F := fun y => F y-G y) (p := p) hK
    (fun u => sub_nonneg.mpr (abs_le.mp (he u)).2)
  rw [E_add hK hF hG] at hl
  rw [E_sub hK hF hG] at hu
  have ha := hM p hp
  rw [Real.norm_eq_abs] at ha
  change |Poisson.E K G p| ≤ _
  rw [abs_le]
  constructor <;> linarith [le_abs_self (Poisson.E K F p),le_abs_self M]

theorem onTests (hK : 128 ≤ K) (h : Regular H) {p : ι → Base}
    (hp : p =O[l] fun _ => (1:ℝ)) :
    OnTests l (fun i => apply K H (p i)) (fun _ => 1) := by
  intro s hs
  obtain ⟨A,_,ha⟩ := hp.exists_pos
  obtain ⟨M,hM,hm⟩ := uniform hK h hs (isCompact_closedBall (0:Base) A)
  exact ⟨M,hM,ha.bound.mono fun i hi f hf => by
    simpa using hm (p i) (by simpa [Metric.mem_closedBall] using hi) f hf⟩

theorem x_derivative (hK : 128 ≤ K) (h : Regular H) (hf : Nice f) (σ x : ℝ) :
    HasDerivAt (fun z => apply K H (σ,z) f) (apply K (diff K (0,1) H) (σ,x) f) x :=
  derivative hK h hf (fun u => (hasDerivAt_const u σ).prodMk (hasDerivAt_id' u)) x

theorem parameter (hK : 128 ≤ K) (h : Regular H) {p q : ι → Base}
    (ht : Twin l d p q (fun _ => 1)) :
    Similar l d (fun i => apply K H (p i)) (fun i => apply K H (q i)) (fun _ => 1) := by
  refine ⟨onTests hK h ht.fst,onTests hK h ht.snd,?_⟩
  intro s hs
  obtain ⟨A,ha,hp⟩ := ht.fst.exists_pos
  obtain ⟨B,hb,hq⟩ := ht.snd.exists_pos
  obtain ⟨C,hc,hh⟩ := ht.gap.exists_pos
  let S := Metric.closedBall (0:Base) (A+B)
  have hS : IsCompact S := isCompact_closedBall 0 _
  obtain ⟨M,hm,hM⟩ := uniform hK (regular_diff hK (1,0) h) hs hS
  obtain ⟨N,hn,hN⟩ := uniform hK (regular_diff hK (0,1) h) hs hS
  refine ⟨(M+N)*C,by positivity,?_⟩
  filter_upwards [hp.bound,hq.bound,hh.bound] with i hi hj he
  simp only [norm_one,mul_one] at hi hj
  have hs₀ (x y : ℝ) (hx : |x| ≤ A+B) (hy : |y| ≤ A+B) : (x,y) ∈ S := by
    simpa [S,Metric.mem_closedBall,Prod.norm_def] using And.intro hx hy
  have h₁ := (norm_fst_le (p i)).trans hi
  have h₂ := (norm_snd_le (p i)).trans hi
  have h₃ := (norm_fst_le (q i)).trans hj
  have h₄ := (norm_snd_le (q i)).trans hj
  simp only [Real.norm_eq_abs] at h₁ h₂ h₃ h₄ he
  intro f hf
  let X (t : ℝ) := ((q i).1+t*((p i).1-(q i).1),(p i).2)
  let Y (t : ℝ) := ((q i).1,(q i).2+t*((p i).2-(q i).2))
  have lx (t : ℝ) (ht : t ∈ seg) : X t ∈ S := by
    apply hs₀
    · rw [abs_le]
      obtain ⟨a,b⟩ := abs_le.mp h₁
      obtain ⟨c,e⟩ := abs_le.mp h₃
      constructor <;> nlinarith [ht.1,ht.2]
    exact h₂.trans (by linarith)
  have ly (t : ℝ) (ht : t ∈ seg) : Y t ∈ S := by
    apply hs₀
    · exact h₃.trans (by linarith)
    rw [abs_le]
    obtain ⟨a,b⟩ := abs_le.mp h₂
    obtain ⟨c,e⟩ := abs_le.mp h₄
    constructor <;> nlinarith [ht.1,ht.2]
  have hfx (z : ℝ) := derivative hK h (hs.nice hf)
    (fun u => (hasDerivAt_id' u).prodMk (hasDerivAt_const u (p i).2)) z
  have hfy (z : ℝ) := x_derivative hK h (hs.nice hf) (q i).1 z
  have x₀ (t : ℝ) := (hfx (X t).1).comp t
    (((hasDerivAt_id' t).mul_const ((p i).1-(q i).1)).const_add (q i).1)
  have y₀ (t : ℝ) := (hfy (Y t).2).comp t
    (((hasDerivAt_id' t).mul_const ((p i).2-(q i).2)).const_add (q i).2)
  have x₁ := scalar_error (L := M*(C*|d i|)) x₀ (fun t ht => by
    rw [abs_mul,one_mul]
    exact mul_le_mul (hM _ (lx t ht) f hf) ((norm_fst_le (p i-q i)).trans he)
      (abs_nonneg _) hm.le)
  have y₁ := scalar_error (L := N*(C*|d i|)) y₀ (fun t ht => by
    rw [abs_mul,one_mul]
    exact mul_le_mul (hN _ (ly t ht) f hf) ((norm_snd_le (p i-q i)).trans he)
      (abs_nonneg _) hn.le)
  simp only [Function.comp_apply,one_mul,zero_mul,add_sub_cancel,add_zero,Prod.mk.eta] at x₁ y₁
  rw [one_mul,abs_le]
  constructor <;> linarith [(abs_le.mp x₁).1,(abs_le.mp x₁).2,(abs_le.mp y₁).1,(abs_le.mp y₁).2]

end Reference
end KineticCanards.Response
