module
public import Solution.TapeCoupling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The complete space of weighted continuous forcings on all four pieces. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
open Asymptotics

namespace KineticCanards.Circuit
open Variance Speed Passage Passage.Stage Response
open EvenDescent (right right_smooth right_deriv)


variable {K b Rm L A ρ s t : ℝ} {P : Physical K b Rm}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}

variable {R r h d e : ℝ} {j : Stage} {n : ℕ} {J I : Drive}


def gauge (L R r : ℝ) (j : Stage) := j.load L R (span r R)
structure Gauge (L R r : ℝ) : Prop where
  cont : ∀ j, ContinuousOn (gauge L R r j) seg
  one : ∀ j, ∀ t ∈ seg, 1 ≤ gauge L R r j t

theorem Gauge.pos (H : Gauge L R r) (j : Stage) (ht : t ∈ seg) : 0 < gauge L R r j t :=
  zero_lt_one.trans_le (H.one _ _ ht)

theorem gauge_scales (H : Scales L R (span r R) (relax L)) (hR : R ≤ 2) : Gauge L R r := by
  refine ⟨fun j => ?_,fun j _ ht => (j.load_bounds H hR ht).1⟩
  have hs := j.size₂_cont H
  cases hj : j.rising
  · exact (hs.sub (continuousOn_const (c := (1:ℝ)))).congr (fun t _ => by simp [gauge,load,size₂,hj])
  exact hs.congr (fun t _ => by simp [gauge,load,size₂,hj])

structure Ball (L R r h : ℝ) (J : Drive) : Prop where
  cont : ∀ n j, ContinuousOn (J n j) seg
  size : ∀ n j, ∀ t ∈ seg, |J n j t| ≤ h*gauge L R r j t
  off : ∀ n j, ∀ t ∉ seg, J n j t = 0

def Apart (L R r d : ℝ) (J I : Drive) :=
  ∀ n j, ∀ t ∈ seg, |J n j t-I n j t| ≤ d*gauge L R r j t

theorem Ball.zero (H : Gauge L R r) (hh : 0 ≤ h) : Ball L R r h 0 := by
  refine ⟨fun _ _ => continuousOn_const (c := (0:ℝ)),fun _ j _ ht => ?_,fun _ _ _ _ => rfl⟩
  exact (abs_zero).trans_le (mul_nonneg hh (H.pos j ht).le)

theorem Ball.near (H : Ball L R r h J) (G : Ball L R r h I) : Apart L R r (2*h) J I :=
  fun n j t ht => (abs_sub ..).trans (by linarith [H.size n j t ht,G.size n j t ht])

theorem Apart.nonneg (H : Apart L R r d J I) (G : Gauge L R r) : 0 ≤ d :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (H 0 uR 0 (by simp))) (G.pos uR (by simp))

theorem Apart.eq (H : Apart L R r 0 J I) (hJ : Ball L R r h J) (hI : Ball L R r h I) :
    J = I := by
  funext n j t
  by_cases ht : t ∈ seg
  · simpa [sub_eq_zero] using H n j t ht
  rw [hJ.off _ _ _ ht,hI.off _ _ _ ht]

namespace Drive
local instance : TopologicalSpace Stage := ⊥
local instance : DiscreteTopology Stage := ⟨rfl⟩

abbrev Space (h : ℝ) := BoundedContinuousFunction (ℕ × Stage × ↥seg) (Icc (-h) h)

def unpack (L R r : ℝ) (f : Space h) : Drive := fun n j t =>
  if ht : t ∈ seg then (f (n,j,⟨t,ht⟩)).val*gauge L R r j t else 0

theorem unpack_eq (f : Space h) (n : ℕ) (j : Stage) (ht : t ∈ seg) :
    unpack L R r f n j t = (f (n,j,⟨t,ht⟩)).val*gauge L R r j t := dite_eq_left ht

theorem unpack_ball (G : Gauge L R r) (f : Space h) : Ball L R r h (unpack L R r f) := by
  refine ⟨fun n j => continuousOn_iff_continuous_domRestrict.mpr ?_,fun n j t ht => ?_,
    fun _ _ _ ht => dite_eq_right ht⟩
  · have hc := continuous_prod_of_discrete_left.mp (continuous_prod_of_discrete_left.mp f.continuous n) j
    exact ((continuous_subtype_val.comp hc).mul
      (continuousOn_iff_continuous_domRestrict.mp (G.cont j))).congr fun u =>
        (unpack_eq f _ _ u.property).symm
  rw [unpack_eq _ _ _ ht,abs_mul,abs_of_pos (G.pos j ht)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (f _).property) (G.pos j ht).le

def pack (G : Gauge L R r) (H : Ball L R r h J) : Space h := by
  let v := fun p : ℕ × Stage × ↥seg => J p.1 p.2.1 p.2.2/gauge L R r p.2.1 p.2.2
  have hv (p) : |v p| ≤ h := by
    unfold v
    rw [abs_div,abs_of_pos (G.pos _ p.2.2.property)]
    exact (div_le_iff₀ (G.pos _ p.2.2.property)).mpr (H.size _ _ _ p.2.2.property)
  have hc : Continuous v := continuous_prod_of_discrete_left.mpr fun n =>
    continuous_prod_of_discrete_left.mpr fun j => continuousOn_iff_continuous_domRestrict.mp
      ((H.cont n j).div (G.cont j) fun _ ht => (G.pos j ht).ne')
  refine ⟨⟨fun p => ⟨v p,abs_le.mp (hv p)⟩,hc.subtype_mk _⟩,2*h,fun p q => ?_⟩
  change dist (v p) (v q) ≤ _
  rw [Real.dist_eq]; exact (abs_sub ..).trans (by linarith [hv p,hv q])

theorem unpack_pack (G : Gauge L R r) (H : Ball L R r h J) :
    unpack L R r (pack G H) = J := by
  funext n j t
  by_cases ht : t ∈ seg
  · rw [unpack_eq _ _ _ ht]; exact div_mul_cancel₀ _ (G.pos j ht).ne'
  exact (dite_eq_right ht).trans (H.off _ _ _ ht).symm

end Drive
end KineticCanards.Circuit
