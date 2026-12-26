module
public import Solution.DualMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform order on every family of smooth polynomially bounded tests. -/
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


def OnTests (l : Filter ι) (A : ι → Action) (w : ι → ℝ) :=
  ∀ s : Set (ℝ → ℝ), Box s → ∃ M > 0, ∀ᶠ i in l, ∀ f ∈ s, |A i f| ≤ M*|w i|

namespace OnTests

theorem eval (H : OnTests l A w) (hf : Bundle φ) : (fun i => A i (φ i)) =O[l] w := by
  obtain ⟨M,_,hh⟩ := H _ hf.range
  exact isBigO_iff.mpr ⟨M,hh.mono fun i hi => hi _ ⟨_,rfl⟩⟩
theorem apply (H : OnTests l A w) (hf : Nice f) : (fun i => A i f) =O[l] w :=
  H.eval (Bundle.reindex hf (fun _ => ()))
theorem comp {p : κ → ι} (H : OnTests l A w) (hp : Tendsto p k l) :
    OnTests k (fun j => A (p j)) (fun j => w (p j)) := by
  intro s hs
  obtain ⟨M,hM,hh⟩ := H s hs
  exact ⟨M,hM,hp.eventually hh⟩

theorem of_eval
    (h : ∀ s : Set (ℝ → ℝ), Box s →
      (fun p => A p.1 p.2.val) =O[across l (fun _ => (univ : Set s))] fun p => w p.1) :
    OnTests l A w := by
  intro s hs
  obtain ⟨M,hM,hh⟩ := (h s hs).exists_pos
  exact ⟨M,hM,(across_iff.mp hh.bound).mono fun i hi f hf => hi ⟨f,hf⟩ trivial⟩

theorem trans (H : OnTests l A w) (h : w =O[l] e) : OnTests l A e := by
  intro s hs
  obtain ⟨M,hM,hh⟩ := H s hs
  obtain ⟨N,hN,hg⟩ := h.exists_pos
  refine ⟨M*N,by positivity,?_⟩
  filter_upwards [hh,hg.bound] with i hi hj
  intro f hf
  rw [mul_assoc]
  exact (hi _ hf).trans (mul_le_mul_of_nonneg_left hj hM.le)

theorem congr (H : OnTests l A w) (he : ∀ᶠ i in l, ∀ f, Nice f → A i f = B i f) :
    OnTests l B w := by
  intro s hs
  obtain ⟨M,hM,hh⟩ := H s hs
  exact ⟨M,hM,(hh.and he).mono fun _ hi f hf => by rw [← hi.2 f (hs.nice hf)]; exact hi.1 f hf⟩

theorem zero : OnTests l (fun _ _ => 0) w :=
  fun _ _ => ⟨1,one_pos,Eventually.of_forall fun _ _ _ => by simp⟩

theorem add (H : OnTests l A w) (G : OnTests l B w) :
    OnTests l (fun i f => A i f+B i f) w := by
  intro s hs
  obtain ⟨M,hM,hh⟩ := H s hs
  obtain ⟨N,hN,hg⟩ := G s hs
  refine ⟨M+N,by positivity,?_⟩
  filter_upwards [hh,hg] with i hi hj
  exact fun f hf => by rw [add_mul]; exact (abs_add_le ..).trans (add_le_add (hi f hf) (hj f hf))

theorem neg (H : OnTests l A w) : OnTests l (fun i f => -A i f) w := by
  intro s hs
  simpa only [abs_neg] using H s hs

theorem sub (H : OnTests l A w) (G : OnTests l B w) :
    OnTests l (fun i f => A i f-B i f) w := by
  simp only [sub_eq_add_neg]; exact H.add G.neg

theorem left (H : OnTests l A w) (hd : d =O[l] e) :
    OnTests l (fun i f => d i*A i f) (fun i => e i*w i) := by
  intro s hs
  obtain ⟨M,hM,hh⟩ := H s hs
  obtain ⟨N,hN,hg⟩ := hd.exists_pos
  refine ⟨N*M,by positivity,?_⟩
  filter_upwards [hh,hg.bound] with i hi hj
  intro f hf
  simp only [Real.norm_eq_abs] at hj
  rw [abs_mul,abs_mul,mul_mul_mul_comm]
  exact mul_le_mul hj (hi _ hf) (abs_nonneg _) (by positivity)

theorem times (H : OnTests l A w) (hd : d =O[l] fun _ => (1:ℝ)) :
    OnTests l (fun i f => d i*A i f) w := by simpa using H.left hd

theorem mul (H : OnTests l A (fun _ => 1)) (hd : d =O[l] e) :
    OnTests l (fun i f => d i*A i f) e := by simpa using H.left hd

theorem modify (H : OnTests l A w) {F : (ℝ → ℝ) → ℝ → ℝ}
    (hf : ∀ s : Set (ℝ → ℝ), Box s → Bundle (fun i : s => F i.val)) :
    OnTests l (fun i f => A i (F f)) w := by
  intro s hs
  obtain ⟨M,hM,hh⟩ := H _ (hf s hs).range
  exact ⟨M,hM,hh.mono fun _ hi f hg => hi _ ⟨⟨f,hg⟩,rfl⟩⟩

theorem slope (H : OnTests l A w) : OnTests l (fun i f => A i (deriv f)) w :=
  H.modify fun _ h => Bundle.slope h
theorem coord (H : OnTests l A w) : OnTests l (fun i f => A i (fun u => u*f u)) w :=
  H.modify fun _ h => Bundle.coord.mul h
theorem power (H : OnTests l A w) (n : ℕ) :
    OnTests l (fun i f => A i (fun u => u^n*f u)) w :=
  H.modify fun _ h => (Bundle.coord.pow n).mul h

end OnTests
end KineticCanards.Response
