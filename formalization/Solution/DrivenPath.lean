module
public import Solution.DrivenEnergy
import Mathlib.Tactic.Linarith

/-! Causality and uniqueness of a continuous solution operator on drivers. -/
@[expose] public section
noncomputable section
open Set Filter Metric MeasureTheory Real
open scoped Topology InnerProductSpace
namespace KineticCanards

theorem Moving.Solves.cont {F : ℝ → Plane → Plane} {p : Plane} {u : ℝ → Plane}
    (hu : Solves F p u) : ContinuousOn u (Ici 0) :=
  fun t ht => (hu.2 t ht).continuousWithinAt

theorem Moving.Solves.right {F : ℝ → Plane → Plane} {p : Plane} {u : ℝ → Plane}
    (hu : Solves F p u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt u (F t (u t)) (Ici t) t :=
  (hu.2 t ht).mono (Ici_subset_Ici.mpr ht)

namespace Driven
abbrev Signal := C(ℝ,ℝ)

variable {K b a ε : ℝ} (h : Range K b ε) {m g n k : Signal} {p q : Plane}

def path (h : Range K b ε) (a : ℝ) (m : Signal) (p : Plane) (g : Signal) (t : ℝ) : Plane :=
  (exists_solution h a m.continuous g.continuous p).choose (max t 0)

theorem solves (a : ℝ) (m : Signal) (p : Plane) (g : Signal) :
    Moving.Solves (vector K b a ε m g) p (path h a m p g) := by
  have hu := (exists_solution h a m.continuous g.continuous p).choose_spec
  have he (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      path h a m p g t = (exists_solution h a m.continuous g.continuous p).choose t := by
    rw [path,max_eq_left ht]
  refine ⟨(he 0 le_rfl).trans hu.1,?_⟩
  intro t ht
  rw [he t ht]
  exact (hu.2 t ht).congr_of_mem he ht

@[simp] theorem path_zero (a : ℝ) (m : Signal) (p : Plane) (g : Signal) :
    path h a m p g 0 = p := (solves h _ _ _ _).1

@[fun_prop] theorem path_continuous (a : ℝ) (m : Signal) (p : Plane) (g : Signal) :
    Continuous (path h a m p g) :=
  (exists_solution h a m.continuous g.continuous p).choose_spec.cont.comp_continuous
    (continuous_id'.max continuous_const) (fun _ => le_max_right _ _)

theorem envelope_bound (a : ℝ) (m : Signal) (p : Plane) (g : Signal) {t T : ℝ}
    (ht : t ∈ Icc 0 T) : ‖path h a m p g t‖^2 ≤ envelope K b a ε m g T p := by
  have hu := solves h a m p g
  have he := energy_integral (u := path h a m p g)
    (u' := fun s => vector K b a ε m g s (path h a m p g s)) ht
    (vector_zero_cont _ _ _ _ m.continuous g.continuous) (fun _ => sq_nonneg _)
    (hu.cont.mono Icc_subset_Ici_self) (fun s hs => hu.right hs.1)
    (fun s _ => energy_zero h _ _ _ _)
  rw [hu.1] at he
  exact he

include h in
theorem compare {u v : ℝ → Plane} (hu : Moving.Solves (vector K b a ε m g) p u)
    (hv : Moving.Solves (vector K b a ε n k) q v) {t C : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ C)
    (hf : ∀ s ∈ Icc 0 t,
      ‖vector K b a ε m g s (v s) - vector K b a ε n k s (v s)‖^2 ≤ C) :
    ‖u t-v t‖^2 ≤ exp (2*t) * (‖p-q‖^2 + t*C) := by
  let D := fun s => vector K b a ε m g s (u s) - vector K b a ε n k s (v s)
  have he := energy_integral (u := u-v) (u' := D) (g := fun _ => C)
    (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩) continuous_const (fun _ => hc)
    ((hu.cont.sub hv.cont).mono Icc_subset_Ici_self)
    (fun s hs => (hu.right hs.1).sub (hv.right hs.1))
    (fun s hs => le_trans (energy_split (G := vector K b a ε n k s (v s))
      (dissipative h a (m s) (g s) (u s) (v s)))
      (add_le_add_right (hf s (Ico_subset_Icc_self hs)) _))
  simpa only [Pi.sub_apply,hu.1,hv.1,setIntegral_const,volume_real_Icc_of_le ht,
    sub_zero,smul_eq_mul] using he

include h in
theorem unique_on {u v : ℝ → Plane} (hu : Moving.Solves (vector K b a ε m g) p u)
    (hv : Moving.Solves (vector K b a ε n k) p v) {t : ℝ} (ht : 0 ≤ t)
    (hm : EqOn m n (Icc 0 t)) (hg : EqOn g k (Icc 0 t)) : u t = v t := by
  have hh := compare h hu hv ht (C := 0) le_rfl (fun s hs => by
    simp [vector,hm hs,hg hs])
  exact sub_eq_zero.mp (by simpa using hh : u t-v t = 0)

theorem causal {t : ℝ} (a : ℝ) (p : Plane) (ht : 0 ≤ t)
    (hm : EqOn m n (Icc 0 t)) (hg : EqOn g k (Icc 0 t)) :
    path h a m p g t = path h a n p k t :=
  unique_on h (solves h _ _ _ _) (solves h _ _ _ _) ht hm hg

end Driven
end KineticCanards
