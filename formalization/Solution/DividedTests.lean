module
public import Solution.TestPropagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Uniform control of divided changes of regular tests, including coincident parameters. -/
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


open scoped Poisson
variable {F₀ : ((ℝ × ℝ) × ℝ) → ℝ} {p q : ι → ℝ × ℝ}

theorem poly_change (H : Poisson.Regular F₀) {s : Set (ℝ × ℝ)}
    (hs : IsCompact s) (hc : Convex ℝ s) (hp : ∀ i, p i ∈ s) (hq : ∀ i, q i ∈ s)
    {B : ℝ} (hB : 0 < B) (he : ∀ i, ‖p i-q i‖ ≤ B*|d i|) :
    Tests.Poly (fun i u => (d i)⁻¹*(F₀ (p i,u)-F₀ (q i,u))) := by
  have aux (v : ℝ × ℝ) : Tests.Poly (fun i : s => fun u => Poisson.paramDir v F₀ (i.val,u)) :=
    (bundle_regular (H.par v) hs (fun i => i.property)).poly
  obtain ⟨m,C,h₁,h₂⟩ := (aux (1,0)).extend
  obtain ⟨n,D,h₃,h₄⟩ := (aux (0,1)).extend
  refine ⟨m+n,B*(C+D),by positivity,fun i u => ?_⟩
  let v := p i-q i
  let X (t : ℝ) := Poisson.line (q i) v t
  have hx (t : ℝ) (ht : t ∈ seg) : X t ∈ s := by
    have ha : X t = t • p i+(1-t) • q i := by
      simp only [X,Poisson.line,v,smul_sub,sub_smul,one_smul]
      abel
    rw [ha]
    exact hc (hp _) (hq _) ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have hd (t : ℝ) := Poisson.param_deriv H (Poisson.line_deriv (q i) v t) u
  have hb (t : ℝ) (ht : t ∈ seg) :
      |Poisson.paramDir v F₀ (X t,u)| ≤ |d i| *(B*(C+D)*(1+|u|)^(m+n)) := by
    have hv : Poisson.paramDir v F₀ (X t,u) =
        v.1*Poisson.paramDir (1,0) F₀ (X t,u)+v.2*Poisson.paramDir (0,1) F₀ (X t,u) := by
      have hh : (v,(0:ℝ)) = v.1 • ((1,0), (0:ℝ)) + v.2 • ((0,1), (0:ℝ)) := by
        ext <;> simp
      rw [Poisson.paramDir,Poisson.δ,hh,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      rfl
    rw [hv]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    have he₁ : |v.1| ≤ B*|d i| := (norm_fst_le v).trans (he i)
    have he₂ : |v.2| ≤ B*|d i| := (norm_snd_le v).trans (he i)
    exact (add_le_add (mul_le_mul he₁ (h₂ (m+n) (by omega) ⟨_,hx t ht⟩ u)
        (abs_nonneg _) (by positivity))
      (mul_le_mul he₂ (h₄ (m+n) (by omega) ⟨_,hx t ht⟩ u) (abs_nonneg _) (by positivity))).trans_eq
        (by ring)
  have hh := scalar_error hd hb
  simp only [v,Poisson.line,one_smul,zero_smul,add_sub_cancel,add_zero] at hh
  rw [abs_mul]
  by_cases hz : d i = 0
  · rw [hz,_root_.inv_zero,abs_zero,zero_mul]; positivity
  rw [abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hz)]
  exact hh

theorem bundle_change (H : Poisson.Regular F₀) {s : Set (ℝ × ℝ)}
    (hs : IsCompact s) (hc : Convex ℝ s) (hp : ∀ i, p i ∈ s) (hq : ∀ i, q i ∈ s)
    {B : ℝ} (hB : 0 < B) (he : ∀ i, ‖p i-q i‖ ≤ B*|d i|) :
    Bundle (fun i u => (d i)⁻¹*(F₀ (p i,u)-F₀ (q i,u))) := by
  refine ⟨fun i => contDiff_const.mul ((nice_regular H _).smooth.sub (nice_regular H _).smooth),?_⟩
  intro n
  induction n generalizing F₀ with
  | zero => simpa [jet] using poly_change H hs hc hp hq hB he
  | succ n ih =>
    have ht (i : ι) : deriv (fun u => (d i)⁻¹*(F₀ (p i,u)-F₀ (q i,u))) =
        fun u => (d i)⁻¹*(Poisson.voltage F₀ (p i,u)-Poisson.voltage F₀ (q i,u)) :=
      funext fun u => (((Poisson.voltage_deriv H _ u).sub (Poisson.voltage_deriv H _ u)).const_mul _).deriv
    simp only [jet,iteratedDeriv_succ',ht]
    exact ih H.volt

end KineticCanards.Response
