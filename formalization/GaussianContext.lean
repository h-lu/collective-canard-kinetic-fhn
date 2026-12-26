module

public import Statement
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian comparisons

Equation (1.11) is the actual planar field in Corollary 1.3. Section 9.5 treats
a different formal calculation in five variables. Neither Gaussian construction
defines the evolving joint law. This file states no theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace KineticCanards.GaussianContext

/-- Gaussian voltage of mean m and variance D/K on the paper's positive parameter range. -/
def voltage (K D m : ℝ) : Measure ℝ :=
  gaussianReal m (D / K).toNNReal

/-- The voltage drift obtained by averaging the cubic against this Gaussian. -/
def averageDrift (K D m w : ℝ) : ℝ :=
  (∫ v, f v ∂(voltage K D m)) - w

/-- The evaluated first-order averaged vector field (1.11), as used by Family.contrast. -/
def firstOrder (K b a ε D : ℝ) : Plane → Plane :=
  field (1 - D / K) b a ε

/-- Coordinates (x,y,s,j,T) in §9.5, with s = Var X / D,
j = Cov(X,Y) / (ε D) and T = Var Y / (ε D). -/
structure Moments where
  x : ℝ
  y : ℝ
  s : ℝ
  j : ℝ
  T : ℝ

/-- Formal moment closure (9.15) for ε,D > 0. This is background only. -/
def closure (K b a ε D : ℝ) (q : Moments) : Moments :=
  let α := K - 1 + q.x ^ 2
  { x := f q.x - q.y - D * q.x * q.s
    y := ε * (q.x + a - b * q.y)
    s := 2 * (1 - (α + D * q.s) * q.s - ε * q.j)
    j := q.s - q.T - (α + D * q.s + ε * b) * q.j
    T := 2 * ε * (q.j - b * q.T) }

end KineticCanards.GaussianContext
