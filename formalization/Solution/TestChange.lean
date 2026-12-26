module
public import Solution.DividedTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Paired action estimates with independent changes of the functional and of its test. -/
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


variable {F₀ : ((ℝ × ℝ) × ℝ) → ℝ} {p q : ι → ℝ × ℝ}

def Changed (l : Filter ι) (d : ι → ℝ) (φ ψ : ι → ℝ → ℝ) :=
  ∃ ξ, InBox l ξ ∧ ∀ᶠ i in l, ∀ u, φ i u-ψ i u = d i*ξ i u

theorem regular_change (H : Poisson.Regular F₀) (h : Twin l d p q (fun _ => 1)) :
    Changed l d (fun i u => F₀ (p i,u)) (fun i u => F₀ (q i,u)) := by
  obtain ⟨A,ha,hx⟩ := h.fst.exists_pos
  obtain ⟨B,hb,hy⟩ := h.snd.exists_pos
  obtain ⟨C,hc,hz⟩ := h.gap.exists_pos
  let s := Metric.closedBall (0:ℝ × ℝ) (A+B)
  let I := {i // p i ∈ s ∧ q i ∈ s ∧ ‖p i-q i‖ ≤ C*|d i|}
  have hh := bundle_change (p := fun i : I => p i) (q := fun i => q i.val) (d := fun i => d i.val)
    H (isCompact_closedBall 0 (A+B)) (convex_closedBall ..) (fun i => i.property.1)
    (fun i => i.property.2.1) hc (fun i => i.property.2.2)
  refine ⟨fun i u => (d i)⁻¹*(F₀ (p i,u)-F₀ (q i,u)),⟨_,hh.range,?_⟩,?_⟩
  · filter_upwards [hx.bound,hy.bound,hz.bound] with i hi hj hk
    refine ⟨⟨i,?_,?_,hk⟩,rfl⟩ <;> simp only [s,Metric.mem_closedBall,dist_zero_right,
      norm_one,mul_one] at * <;> linarith
  filter_upwards [h.gap.eq_zero_imp] with i hi
  intro u
  by_cases hd : d i = 0
  · rw [sub_eq_zero.mp (hi hd),hd,zero_mul,sub_self]
  exact (mul_inv_cancel_left₀ hd _).symm

theorem OnTests.change (H : OnTests l A w) (h : ∀ᶠ i in l, Acts (A i))
    (hp : ∀ᶠ i in l, Nice (φ i) ∧ Nice (ψ i)) (he : Changed l d φ ψ) :
    (fun i => A i (φ i)-A i (ψ i)) =O[l] fun i => w i*d i := by
  obtain ⟨ξ,⟨s,hs,hi⟩,hh⟩ := he
  have hv := H.on (show InBox l ξ from ⟨s,hs,hi⟩)
  refine (hv.mul (isBigO_refl d l)).congr' ?_ .rfl
  filter_upwards [h,hp,hi,hh] with i h₁ h₂ h₃ h₄
  rw [← h₁.sub h₂.1 h₂.2,funext h₄,h₁.cmul _ (hs.nice h₃),mul_comm]

structure Similar (l : Filter ι) (d : ι → ℝ) (A B : ι → Action) (w : ι → ℝ) : Prop where
  fst : OnTests l A w
  snd : OnTests l B w
  diff : OnTests l (fun i f => A i f-B i f) (fun i => w i*d i)

namespace Similar
variable {P Q : ι → Action}
theorem gap (H : Similar l d A B (fun _ => 1)) : OnTests l (fun i f => A i f-B i f) d := by
  simpa using H.diff
theorem eval (H : Similar l d A B w) (hf : Nice f) :
    Twin l d (fun i => A i f) (fun i => B i f) w :=
  ⟨H.fst.apply hf,H.snd.apply hf,H.diff.apply hf⟩

theorem regular (H : Similar l d A B w) (ha : ∀ᶠ i in l, Acts (B i))
    (hf : Poisson.Regular F₀) (h : Twin l d p q (fun _ => 1)) :
    Twin l d (fun i => A i (fun u => F₀ (p i,u))) (fun i => B i (fun u => F₀ (q i,u))) w := by
  have h₁ := inBox_regular hf h.fst
  have h₂ := inBox_regular hf h.snd
  have hg := H.snd.change ha (Eventually.of_forall fun i =>
    ⟨nice_regular hf (p i),nice_regular hf (q i)⟩) (regular_change hf h)
  exact ⟨H.fst.on h₁,H.snd.on h₂,((H.diff.on h₁).add hg).congr (fun _ => by ring) fun _ => rfl⟩

theorem trans (H : Similar l d A B w) (he : w =O[l] z) : Similar l d A B z :=
  ⟨H.fst.trans he,H.snd.trans he,H.diff.trans (he.mul (isBigO_refl ..))⟩
theorem add (H : Similar l d A B w) (G : Similar l d P Q w) :
    Similar l d (fun i f => A i f+P i f) (fun i f => B i f+Q i f) w :=
  ⟨H.fst.add G.fst,H.snd.add G.snd,(H.diff.add G.diff).congr
    (Eventually.of_forall fun _ _ _ => by ring)⟩
theorem sub (H : Similar l d A B w) (G : Similar l d P Q w) :
    Similar l d (fun i f => A i f-P i f) (fun i f => B i f-Q i f) w :=
  ⟨H.fst.sub G.fst,H.snd.sub G.snd,(H.diff.sub G.diff).congr
    (Eventually.of_forall fun _ _ _ => by ring)⟩
theorem left {x y : ι → ℝ} (H : Similar l d A B w) (G : Twin l d x y z) :
    Similar l d (fun i f => x i*A i f) (fun i f => y i*B i f) (fun i => z i*w i) := by
  refine ⟨H.fst.left G.fst,H.snd.left G.snd,?_⟩
  have hx := H.diff.left G.fst
  have hy := H.snd.left G.diff
  simp only [mul_assoc,mul_comm (d _) (w _)] at hx hy ⊢
  exact (hx.add hy).congr (Eventually.of_forall fun _ _ _ => by ring)

theorem times {x y : ι → ℝ} (H : Similar l d A B w) (G : Twin l d x y (fun _ => 1)) :
    Similar l d (fun i f => x i*A i f) (fun i f => y i*B i f) w := by simpa using H.left G
theorem mul {x y : ι → ℝ} (H : Similar l d A B (fun _ => 1)) (G : Twin l d x y z) :
    Similar l d (fun i f => x i*A i f) (fun i f => y i*B i f) z := by simpa using H.left G

theorem slope (H : Similar l d A B w) :
    Similar l d (fun i f => A i (deriv f)) (fun i f => B i (deriv f)) w :=
  ⟨H.fst.slope,H.snd.slope,H.diff.slope⟩
theorem coord (H : Similar l d A B w) :
    Similar l d (fun i f => A i (fun u => u*f u)) (fun i f => B i (fun u => u*f u)) w :=
  ⟨H.fst.coord,H.snd.coord,H.diff.coord⟩

end Similar
end KineticCanards.Response
