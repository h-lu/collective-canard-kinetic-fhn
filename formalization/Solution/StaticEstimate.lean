module
public import Solution.StaticDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform physical comparison after calibrating the recovery coordinate. -/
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

variable {v₀ v₁ W₀ : Zone ι → ℝ} {R : ι → ℝ}

def referenceLaw (hK : 128 ≤ K) (σ x : ℝ) :=
  if hd : 0 < σ^2 then Gibbs.base hK hd x else Gibbs.base hK zero_lt_one x

theorem referenceLaw_eq (hK : 128 ≤ K) (hd : 0 < σ^2) (x : ℝ) :
    referenceLaw hK σ x = Gibbs.base hK hd x := by rw [referenceLaw,dite_eq_left hd]

def calibratedLaw (K b : ℝ) (X : ι → Slice) :=
  readAt fun y => Static.calibrated K b (X y)
def localLaw (hK : 128 ≤ K) (X : ι → Slice) (p : Zone ι) :=
  referenceLaw hK (lift (sigma X) p) (stateX X p)

theorem Strand.proximity (S : Strand l K b X v₀ W R) (hs : ∀ᶠ y in l, 0 < sigma X y) :
    (fun p => W₂ (calibratedLaw K b X p) (localLaw S.good.params.strong X p)) =O[zone l]
      fun p => lift (sigma X) p * Response.wide X W p := by
  obtain ⟨B,_,hb⟩ := S.good.height.fixed_bound
  have hr := S.recovery.sq
  simp only [one_pow] at hr
  obtain ⟨C,hC,hc⟩ := hr.fixed_bound
  obtain ⟨L,_,hl⟩ := S.rate.positive_bound (S.weighted.pos.mono fun _ h => h.le)
  have ha := Static.coefficient_pos hC B L
  apply order_of_square
  refine IsBigO.by_le (show 0 ≤ Static.coefficient B C L+C by positivity) (zone_iff.mpr ?_)
  filter_upwards [S.good.valid,S.good.long,S.weighted,S.travel,S.good.center,hs,
    S.good.small.eventually (Static.exact_small S.good.params B),
    S.good.small.abs.eventually (ge_mem_nhds (by simp : |(0:ℝ)| < 1)),
    zone_iff.mp hb,zone_iff.mp hc,zone_iff.mp hl] with y hy hn hw hm hu hs he hσ hb hc hl
  intro i t ht
  have hV (i : ℕ) (t : ℝ) (ht : t ∈ seg) :
      mean ((X y).law K b i t) (fun z => V z^2) ≤ C := (le_abs_self _).trans (hc i t ht)
  have hE := he (X y) rfl hs hy hn _ (hb i t ht)
  have hg := Static.instant S.good.params hy hn hw hm.1 hm.2 hl hu hb hσ hV hC ht hE
  have hd := sq_pos_of_pos hs
  have hh := Static.distance S.good.params hy ht hE hd
  rw [abs_of_nonneg (sq_nonneg _),localLaw,referenceLaw_eq _ (show 0 < lift (sigma X) (y,i,t)^2 from hd)]
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (hV i t ht) (sq_nonneg _))).trans ?_)
  let σ := (X y).input.σ
  let r := (X y).input.r
  let w := series W y i t
  let A := Static.coefficient B C L
  change σ^2*(A*(r+w)^2)+(σ*r)^2*C ≤ (A+C)*(σ*(r+w))^2
  have hr : 0 ≤ r := (hy.offset _).small.1
  have hp : 0 < w := hw.pos i ht
  rw [add_mul A]
  have hz := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (le_add_of_nonneg_right hp.le) 2)
      (sq_nonneg σ)) hC.le
  linarith only [hz]

end KineticCanards.Response
