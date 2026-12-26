module
public import Solution.DrivenPath
public import Solution.LocalDescent
import Mathlib.Tactic.Linarith

/-! Dependence on a continuous driving signal in the compact-open topology. -/
@[expose] public section
noncomputable section
open Set Filter Metric MeasureTheory Real
open scoped Topology
namespace KineticCanards.Driven

variable {K b ε : ℝ} (h : Range K b ε) (a : ℝ) (m : Signal)

theorem drift_cont {Z : Type*} [TopologicalSpace Z] (K b a ε : ℝ)
    {m g : Z → ℝ} {p : Z → Plane} (hm : Continuous m) (hg : Continuous g) (hp : Continuous p) :
    Continuous (fun z => drift K b a ε (m z) (g z) (p z)) := by
  have H := (smooth K b a ε).continuous.comp ((hm.prodMk hg).prodMk hp)
  exact H

theorem path_input_continuous {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun z : Plane × Signal => path h a m z.1 z.2 t) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro d hd
  let v := path h a m z.1 z.2
  let F := fun p : (Plane × Signal) × ℝ =>
    ‖vector K b a ε m p.1.2 p.2 (v p.2) - vector K b a ε m z.2 p.2 (v p.2)‖^2
  have hv : Continuous v := path_continuous _ _ _ _ _
  have hF : Continuous F := by
    have hv' := hv.comp (continuous_snd (X := Plane × Signal))
    have hm' := m.continuous.comp (continuous_snd (X := Plane × Signal))
    have hg' := z.2.continuous.comp (continuous_snd (X := Plane × Signal))
    have he : Continuous (fun p : (Plane × Signal) × ℝ => p.1.2 p.2) :=
      continuous_fst.snd.eval continuous_snd
    exact ((drift_cont K b a ε hm' he hv').sub (drift_cont K b a ε hm' hg' hv')).norm.pow 2
  let G := fun p : (Plane × Signal) × ℝ => exp (2*t) * (‖p.1.1-z.1‖^2 + t*F p)
  have hG : Continuous G :=
    continuous_const.mul (((continuous_fst.fst.sub continuous_const).norm.pow 2).add
      (continuous_const.mul hF))
  have hs := uniform_lt (isCompact_Icc (a := (0:ℝ)) (b := t)) (p := z)
    hG (continuous_const (y := d^2)) (fun s _ => by simp [G,F,sq_pos_of_pos hd])
  filter_upwards [hs] with y hy
  have hf : Continuous (fun s => F (y,s)) := hF.comp (continuous_const.prodMk continuous_id')
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hf.continuousOn
  have h₁ := compare h (solves h a m y.1 y.2) (solves h a m z.1 z.2) ht
    (C := F (y,s)) (sq_nonneg _) (fun r hr => hmax hr)
  rw [dist_eq_norm_sub]
  exact (sq_lt_sq₀ (norm_nonneg _) hd.le).mp (h₁.trans_lt (hy s hs))

/-- State in the original coordinates. In applications the driver starts at zero. -/
def state (h : Range K b ε) (a : ℝ) (m : Signal) (p : Plane) (g : Signal) (t : ℝ) :=
  shift (g t) (path h a m p g t)

@[simp] theorem state_voltage (p : Plane) (g : Signal) (t : ℝ) :
    state h a m p g t 0 = path h a m p g t 0 + g t := rfl

@[simp] theorem state_recovery (p : Plane) (g : Signal) (t : ℝ) :
    state h a m p g t 1 = path h a m p g t 1 := rfl

theorem state_zero (p : Plane) {g : Signal} (hg : g 0 = 0) : state h a m p g 0 = p := by
  rw [state,hg,path_zero]
  exact dist_eq_zero.mp (by rw [dist_shift,abs_zero])

theorem shift_cont {Z : Type*} [TopologicalSpace Z] {X : Z → Plane} {g : Z → ℝ}
    (hx : Continuous X) (hg : Continuous g) : Continuous (fun z => shift (g z) (X z)) := by
  have hf := (coordinate_lipschitz 0).continuous.comp hx
  have hw := (coordinate_lipschitz 1).continuous.comp hx
  exact point_continuous.comp ((hf.add hg).prodMk hw)

@[fun_prop] theorem state_continuous (p : Plane) (g : Signal) :
    Continuous (state h a m p g) := shift_cont (path_continuous _ _ _ _ _) g.continuous

theorem state_input_continuous {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun z : Plane × Signal => state h a m z.1 z.2 t) :=
  shift_cont (path_input_continuous h a m ht) (continuous_snd.eval continuous_const)

theorem state_causal {p : Plane} {g n k : Signal} {t : ℝ} (ht : 0 ≤ t)
    (hm : EqOn m n (Icc 0 t)) (hg : EqOn g k (Icc 0 t)) :
    state h a m p g t = state h a n p k t := by
  rw [state,state,causal h _ _ ht hm hg,hg (right_mem_Icc.mpr ht)]

end KineticCanards.Driven
