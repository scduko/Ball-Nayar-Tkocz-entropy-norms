/-
# The square (Section 7.1): definitions

Let `(U, V)` be uniform on `[-1, 1]²`. For `0 ≤ t ≤ 1` the entropy exponential of `U + t V` is
`2 (1 + λ_q t)^{1/(1-q)}` with `λ_q = (1 - q)/(1 + q)` (and `2 e^{t/2}` at `q = 1`), its variance
is `(1 + t²)/3`, and the ratio of the second derivatives of `N_q` and `σ` is the function
`Γ_q(t)` of (7.2). The minimum of `Γ_q` over `[0, 1]`, attained at `t_q`, is the exact planar
constant of Theorem 8.1.
-/
import BNT.BestConst.Defs

open MeasureTheory Real Set

namespace BNT

/-- The square `[-1, 1]²` in `ℝ × ℝ`. -/
def squareBody : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

/-- The square `[-1, 1]²` in `EuclideanSpace ℝ (Fin 2)`. -/
def squareBodyE : Set (EuclideanSpace ℝ (Fin 2)) := {x | (x 0, x 1) ∈ squareBody}

namespace Square

/-- `λ_q = (1 - q) / (1 + q)`. -/
noncomputable def lam (q : ℝ) : ℝ := (1 - q) / (1 + q)

/-- `N_q(U + t V) / 2` for `0 ≤ t ≤ 1`, see (7.1). -/
noncomputable def pow (q t : ℝ) : ℝ :=
  if q = 1 then Real.exp (t / 2) else (1 + lam q * t) ^ (1 - q)⁻¹

/-- The curvature ratio `Γ_q(t)` of (7.2). -/
noncomputable def gamma (q t : ℝ) : ℝ :=
  2 * √3 * q / (1 + q) ^ 2 * (1 + t ^ 2) ^ (3 / 2 : ℝ) * pow q t ^ (2 * q - 1)

/-- The minimizer `t_q` of `Γ_q` on `[0, 1]`: `0` for `q ≥ 1/2`, and the positive root of
`(2 - q) t² + 3 (1 + q) t = 1 - 2 q` for `0 < q < 1/2`. -/
noncomputable def tq (q : ℝ) : ℝ :=
  if 1 / 2 ≤ q then 0
  else (-(3 * (1 + q)) + √(9 * (1 + q) ^ 2 + 4 * (2 - q) * (1 - 2 * q))) / (2 * (2 - q))

end Square

/-- The exact planar constant `min_{0 ≤ t ≤ 1} Γ_q(t) = Γ_q(t_q)` of Theorem 8.1. -/
noncomputable def planarConst (q : ℝ) : ℝ := Square.gamma q (Square.tq q)

end BNT
