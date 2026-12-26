module
public import Solution.UniformOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A simultaneous order estimate on two paths and their difference. No lower bound on the distance parameter is needed. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
variable {f g d u v w z : ι → ℝ}

namespace KineticCanards

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {x y x' y' : ι → E}

structure Twin (l : Filter ι) (d : ι → ℝ) (x y : ι → E) (w : ι → ℝ) : Prop where
  fst : x =O[l] w
  snd : y =O[l] w
  diff : (fun i => x i-y i) =O[l] fun i => w i*d i

namespace Twin
theorem same (h : x =O[l] w) : Twin l d x x w := by
  refine ⟨h,h,isBigO_iff.mpr ⟨0,?_⟩⟩
  simp

theorem self (w : ι → ℝ) : Twin l d w w w := same (isBigO_refl w l)
theorem const (x : E) : Twin l d (fun _ => x) (fun _ => x) (fun _ => 1) :=
  same (isBigO_const_one _ _ _)

theorem zero : Twin l d (fun _ => (0:E)) (fun _ => 0) w :=
  same (isBigO_iff.mpr ⟨0,by simp⟩)

theorem one (h₁ : x =O[l] fun _ => (1:ℝ)) (h₂ : y =O[l] fun _ => (1:ℝ))
    (h : (fun i => x i-y i) =O[l] d) : Twin l d x y (fun _ => 1) :=
  ⟨h₁,h₂,by simpa using h⟩

theorem gap (h : Twin l d x y (fun _ => 1)) : (fun i => x i-y i) =O[l] d := by
  simpa using h.diff

theorem swap (h : Twin l d x y w) : Twin l d y x w :=
  ⟨h.snd,h.fst,h.diff.neg_left.congr (fun _ => neg_sub ..) (fun _ => rfl)⟩

theorem comp {p : κ → ι} (h : Twin l d x y w) (hp : Tendsto p k l) :
    Twin k (fun j => d (p j)) (fun j => x (p j)) (fun j => y (p j)) (fun j => w (p j)) :=
  ⟨h.fst.comp_tendsto hp,h.snd.comp_tendsto hp,h.diff.comp_tendsto hp⟩

theorem along (h : Twin l d x y w) (I : ι → Set κ) :
    Twin (across l I) (fun p => d p.1) (fun p => x p.1) (fun p => y p.1) (fun p => w p.1) :=
  h.comp (across_fst _ _)

theorem trans (h : Twin l d x y w) (hw : w =O[l] z) : Twin l d x y z :=
  ⟨h.fst.trans hw,h.snd.trans hw,h.diff.trans (hw.mul (isBigO_refl _ _))⟩

theorem enlarge (h : Twin l d x y w) (hd : d =O[l] z) : Twin l z x y w :=
  ⟨h.fst,h.snd,h.diff.trans ((isBigO_refl _ _).mul hd)⟩

theorem congr (h : Twin l d x y w) (hx : x =ᶠ[l] x') (hy : y =ᶠ[l] y') :
    Twin l d x' y' w :=
  ⟨h.fst.congr' hx .rfl,h.snd.congr' hy .rfl,h.diff.congr' (hx.sub hy) .rfl⟩

theorem rhs (h : Twin l d x y w) (hw : w =ᶠ[l] z) : Twin l d x y z :=
  h.trans ((isBigO_refl w l).congr' .rfl hw)

theorem pair {s t : ι → F} (h : Twin l d x y w) (q : Twin l d s t w) :
    Twin l d (fun i => (x i,s i)) (fun i => (y i,t i)) w :=
  ⟨h.fst.pair q.fst,h.snd.pair q.snd,h.diff.pair q.diff⟩

theorem add (h : Twin l d x y w) (q : Twin l d x' y' w) :
    Twin l d (fun i => x i+x' i) (fun i => y i+y' i) w :=
  ⟨h.fst.add q.fst,h.snd.add q.snd,(h.diff.add q.diff).congr
    (fun _ => (add_sub_add_comm ..).symm) (fun _ => rfl)⟩

theorem sub (h : Twin l d x y w) (q : Twin l d x' y' w) :
    Twin l d (fun i => x i-x' i) (fun i => y i-y' i) w :=
  ⟨h.fst.sub q.fst,h.snd.sub q.snd,(h.diff.sub q.diff).congr
    (fun _ => sub_sub_sub_comm ..) (fun _ => rfl)⟩

theorem neg (h : Twin l d x y w) : Twin l d (fun i => -x i) (fun i => -y i) w :=
  ⟨h.fst.neg_left,h.snd.neg_left,h.diff.neg_left.congr (fun _ => by abel) (fun _ => rfl)⟩

theorem mul (h : Twin l d f g w) (q : Twin l d u v z) :
    Twin l d (fun i => f i*u i) (fun i => g i*v i) (fun i => w i*z i) := by
  refine ⟨h.fst.mul q.fst,h.snd.mul q.snd,?_⟩
  have hh := (h.diff.mul q.fst).congr (fun _ => rfl) (fun i => mul_right_comm _ (d i) (z i))
  have hq := (h.snd.mul q.diff).congr (fun _ => rfl) (fun i => (mul_assoc _ _ _).symm)
  exact (hh.add hq).congr (fun _ => by ring) (fun _ => rfl)

theorem times (h : Twin l d f g (fun _ => 1)) (q : Twin l d u v z) :
    Twin l d (fun i => f i*u i) (fun i => g i*v i) z := by simpa using h.mul q

theorem mul_bdd (h : Twin l d f g w) (q : Twin l d u v (fun _ => 1)) :
    Twin l d (fun i => f i*u i) (fun i => g i*v i) w := by simpa using h.mul q

theorem const_mul (h : Twin l d f g w) (c : ℝ) :
    Twin l d (fun i => c*f i) (fun i => c*g i) w := (const c).times h

theorem mul_const (h : Twin l d f g w) (c : ℝ) :
    Twin l d (fun i => f i*c) (fun i => g i*c) w := h.mul_bdd (const c)

theorem pow (h : Twin l d f g w) (n : ℕ) :
    Twin l d (fun i => f i^n) (fun i => g i^n) (fun i => w i^n) := by
  induction n with
  | zero => simpa using (const (l := l) (d := d) (1:ℝ))
  | succ n ih => simpa only [pow_succ] using ih.mul h

end Twin
end KineticCanards
