module
public import Solution.SteinEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the same probability space compare the perturbed process to the
reference process. The equations for the coordinate differences are
classical right derivative identities. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace KineticCanards.Rise
open Driven Wiener

def delta (ν μ : ℝ → Law) (t : ℝ) := x (ν t) - x (μ t)

structure Gap (K b ε h : ℝ) (S d j : ℝ → ℝ) : Prop where
  init : d 0 = h
  initY : j 0 = 0
  cont : Continuous d
  contY : Continuous j
  eq : ∀ r ≥ 0, ∃ L ≥ K-1, HasDerivWithinAt d (K*S r-j r-L*d r) (Ici r) r
  eqY : ∀ r ≥ 0, HasDerivWithinAt j (ε*(d r-b*j r)) (Ici r) r

structure Pair (K b ε h : ℝ) (ν μ : ℝ → Law) (X Y : ℝ → Space → Plane) : Prop where
  continuous : ContinuousOn (delta ν μ) (Ici 0)
  init : delta ν μ 0 = h
  first : ∀ t ≥ 0, MeasurePreserving (X t) (product (μ 0)) (ν t).val
  second : ∀ t ≥ 0, MeasurePreserving (Y t) (product (μ 0)) (μ t).val
  gap : ∀ z, Gap K b ε h (delta ν μ) (fun t => X t z 0 - Y t z 0) (fun t => X t z 1 - Y t z 1)

variable {K b ε h a D : ℝ} {ν μ : ℝ → Law}

theorem gap_of_signal (hr : Driven.Range K b ε) (a h : ℝ) (m n : Signal)
    (p : Plane) (g : Signal) {S : ℝ → ℝ} (hs : ∀ t ≥ 0, m t-n t = S t) :
    Gap K b ε h S
      (fun t => state hr a m (shift h p) g t 0 - state hr a n p g t 0)
      (fun t => state hr a m (shift h p) g t 1 - state hr a n p g t 1) := by
  have hc (l : Signal) (q : Plane) (i : Fin 2) :
      Continuous (fun t => path hr a l q g t i) :=
    (coordinate_lipschitz i).continuous.comp (path_continuous hr a l q g)
  simp only [state_voltage,state_recovery,add_sub_add_right_eq_sub]
  refine ⟨by simp [shift],by simp [shift],(hc _ _ _).sub (hc _ _ _),
    (hc _ _ _).sub (hc _ _ _),?_,?_⟩
  · intro r hr'
    have he := (centered_voltage hr a m (shift h p) g hr').sub (centered_voltage hr a n p g hr')
    rw [force_difference,hs r hr'] at he
    refine ⟨_,friction_lower K (state hr a m (shift h p) g r 0) (state hr a n p g r 0),?_⟩
    simp only [state_voltage,state_recovery,add_sub_add_right_eq_sub] at he ⊢
    exact he
  intro r hr'
  have he := (path_deriv hr a m (shift h p) g 1 hr').sub (path_deriv hr a n p g 1 hr')
  simp only [vector,drift_recovery] at he
  convert! he using 1
  ring

theorem pair_exists (hr : Driven.Range K b ε) (hd : 0 ≤ D)
    (hf : FP K b a ε D (Ici 0) ν) (hg : FP K b a ε D (Ici 0) μ)
    (h₀ : ν 0 = shifted h (μ 0)) :
    ∃ X Y, Pair K b ε h ν μ X Y := by
  obtain ⟨m,hm,he⟩ := restart_representation hr hd hf (TimeDomain.forward 0) (u := 0) Subset.rfl
  obtain ⟨n,hn,he'⟩ := restart_representation hr hd hg (TimeDomain.forward 0) (u := 0) Subset.rfl
  simp only [sub_zero] at he he' hm hn
  let : IsProbabilityMeasure (μ 0).val := (μ 0).property.1
  have hx : MeasurePreserving (shift h) (μ 0).val (ν 0).val :=
    ⟨(shift_continuous h).measurable,by rw [h₀,shifted_val]⟩
  refine ⟨fun t z => state hr a m (shift h z.1) (noise D z.2) t, random hr a D n,
    hf.1.meanX.sub hg.1.meanX,by simp [delta,h₀],?_,?_,?_⟩
  · intro t ht
    exact endpoint_map hr a hd m hx ht (he t ht)
  · intro t ht
    rw [he' t ht]
    exact evolution_map hr a hd n (μ 0) ht
  · intro z
    exact gap_of_signal hr a h m n z.1 (noise D z.2) (fun t ht => by rw [hm t ht,hn t ht]; rfl)

end KineticCanards.Rise
