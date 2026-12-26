module

public import Solution.Continuation
import Mathlib.Tactic.Linarith

/-!
Strict Lyapunov criterion on a compact trapping region. Only derivatives
along the given trajectory are used. Neither differentiability of a flow
in initial data nor a planar classification of limit sets is needed.
-/

public section
noncomputable section
open Set Filter Metric
open scoped Topology

namespace KineticCanards

/-- A decreasing function with a negative slope bounded away from zero above
each positive level eventually crosses every positive level. -/
theorem eventually_under_level {W W' : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' t) (Ici 0) t)
    (hn : ∀ t ∈ Ici (0 : ℝ), W' t ≤ 0)
    (hs : (∀ t ∈ Ici (0 : ℝ), a ≤ W t) →
      ∃ d : ℝ, d < 0 ∧ ∀ t ∈ Ici (0 : ℝ), W' t ≤ d) :
    ∀ᶠ t in atTop, W t < a := by
  have hc : ContinuousOn W (Ici 0) := fun t ht => (hd t ht).continuousWithinAt
  have hi : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt W (W' t) t :=
    fun t ht => (hd t (mem_Ici.mpr (le_of_lt ht))).hasDerivAt (Ici_mem_nhds ht)
  have hm : AntitoneOn W (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) hc ?_ ?_
    · rw [interior_Ici]
      exact fun t ht => (hi t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hi t ht).deriv]
      exact hn t (mem_Ici.mpr (le_of_lt ht))
  suffices ex : ∃ t ∈ Ici (0 : ℝ), W t < a by
    obtain ⟨t, ht, h⟩ := ex
    filter_upwards [eventually_ge_atTop t] with s hs
    exact lt_of_le_of_lt (hm ht (le_trans ht hs) hs) h
  by_contra! h
  obtain ⟨d, hd₀, hbound⟩ := hs h
  have hw : 0 < W 0 := ha.trans_le (h 0 le_rfl)
  let T := W 0 / (-d)
  have hT : 0 < T := div_pos hw (neg_pos.mpr hd₀)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope W W' hT
    (hc.mono Icc_subset_Ici_self) (fun t ht => hi t ht.1)
  rw [sub_zero, eq_div_iff hT.ne'] at he
  have hcancel : d * T = -W 0 := by
    have h' := mul_div_cancel₀ (W 0) (neg_ne_zero.mpr hd₀.ne)
    change d * (W 0 / -d) = _
    rw [neg_mul] at h'
    linarith
  linarith [mul_le_mul_of_nonneg_right (hbound s hs.1.le) hT.le, h T hT.le]

/-- On a compact trapping region, strict energy and dissipation suffice to
prove convergence of the entire forward path. -/
theorem tendsto_of_lyapunov {E : Type*} [MetricSpace E] {u : ℝ → E} {q : E}
    {s : Set E} (hc : IsCompact s) (hu : MapsTo u (Ici 0) s)
    {V D : E → ℝ} (hV : Continuous V) (hD : Continuous D)
    (h0 : V q = 0) (hpos : ∀ z, z ≠ q → 0 < V z)
    (hnonpos : ∀ z, D z ≤ 0) (hneg : ∀ z, z ≠ q → D z < 0)
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r => V (u r)) (D (u t)) (Ici 0) t) :
    Tendsto u atTop (𝓝 q) := by
  rw [Metric.tendsto_nhds]
  intro r hr
  by_cases hne : (s ∩ {z | r ≤ dist z q}).Nonempty
  · have hk : IsCompact (s ∩ {z | r ≤ dist z q}) :=
      hc.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
    obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn hne hV.continuousOn
    have hε : 0 < V x := hpos x (dist_pos.mp (hr.trans_le hx.2))
    have he : ∀ᶠ t in atTop, V (u t) < V x := by
      refine eventually_under_level (W := V ∘ u) (W' := D ∘ u) hε hd
        (fun t _ => hnonpos (u t)) ?_
      intro hall
      have hset : MapsTo u (Ici 0) (s ∩ {z | V x ≤ V z}) :=
        fun t ht => ⟨hu ht, hall t ht⟩
      have hk : IsCompact (s ∩ {z | V x ≤ V z}) :=
        hc.inter_right (isClosed_le continuous_const hV)
      obtain ⟨z, hz, hmax⟩ :=
        hk.exists_isMaxOn ⟨u 0, hset le_rfl⟩ hD.continuousOn
      have hzq : z ≠ q := by
        intro heq
        have hv : V x ≤ V z := hz.2
        rw [heq, h0] at hv
        exact hε.not_ge hv
      exact ⟨D z, hneg z hzq, fun t ht => hmax (hset ht)⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ), he] with t ht hlt
    exact lt_of_not_ge (fun h => hlt.not_ge (hmin ⟨hu ht, h⟩))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact lt_of_not_ge (fun h => hne ⟨u t, hu ht, h⟩)

end KineticCanards
