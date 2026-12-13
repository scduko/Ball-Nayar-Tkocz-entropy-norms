/-
# A three-dimensional example (Section 7.2)

For `q ≥ 4` let `δ(z) = |z| / (√q (1 - |z|))` for `|z| < 1` and
`K_q = {(z, y, u) : |z| < 1, |u| + max(|y|, δ(z)) ≤ 1}`, a centrally symmetric convex body in
`ℝ³`. The first two coordinates of a uniform point of `K_q` have density
`F(z, y) = k_q (1 - max(|y|, δ(z)))₊`, whose vertical sections are the truncated triangles of
Figure 1. Comparing the density of `Z + t Y` with that of `Z` to second order in `t` bounds
`N_q(Z + t Y)` above by a function agreeing with it at `t = 0`, and gives `c ≲ q⁻²` for every
deficit constant `c` of the uniform law on `K_q`.

The development is split as follows.
* `BNT/ThreeDim/Body.lean` : `ThreeDim.delta`, `ThreeDim.body`, and the geometry of `K_q`.
* `BNT/ThreeDim/Planar.lean` : `ThreeDim.planarDensity`, the planar marginal of the uniform law
  on `K_q`; it is a centrally symmetric log-concave probability density.
* `BNT/ThreeDim/Sections.lean` : the density `p_t = k_q (1 - g_t)` of `Z + t Y` and the bound
  `p_t ≥ p_0 - k_q t² (2 δ² δ'² + (16/3) Q δ³)` on the support of `Z`.
* `BNT/ThreeDim/Upper.lean` : the tangent line inequality for `x ↦ x^q` turns this into
  `N_q(Z + t Y) - N_q(Z) ≲ t² q⁻²`, which is compared with `σ(Z + t Y) - σ(Z) ≳ t²` using the
  convexity and evenness of `N_q - c σ` along the line.

The paper tests the density of `Z + t Y` against `p^{q-1}` by Hölder's inequality and
differentiates `H(t) = E p^{q-1}(Z + t Y)` twice; the tangent line inequality
`p_t^q ≥ p^q + q p^{q-1} (p_t - p)` used here is the same first-order comparison, and the
pointwise bound on `p_t - p` replaces the differentiation under the integral sign.
-/
import BNT.ThreeDim.Upper

open MeasureTheory Real Set

namespace BNT

namespace ThreeDim

/-- `K_q` is a centrally symmetric convex body. -/
theorem isSymmConvexBody_body {q : ℝ} (hq : 0 < q) : IsSymmConvexBody (body q) :=
  body_isSymmConvexBody hq

/-- **The three-dimensional example.** There is an absolute constant `C` such that for every
`q ≥ 4`, every deficit constant `c` for the uniform law on `K_q` satisfies `c ≤ C / q²`. -/
theorem exists_upper : ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 4 ≤ q → ∀ c : ℝ,
    IsDeficitConstFor q c (uniformDensity (body q)) → c ≤ C / q ^ 2 :=
  ⟨212992 * Real.exp 12, by positivity, fun _ hq _ hc => deficitConst_le hq hc⟩

end ThreeDim

/-- **Theorem 1.2**, upper bound in dimension three: `C_{q,3}^unif ≲ q⁻²` for `q ≥ 4`. -/
theorem exists_isDeficitConstUnif_three_le : ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 4 ≤ q → ∀ c : ℝ,
    IsDeficitConstUnif q 3 c → c ≤ C / q ^ 2 := by
  obtain ⟨C, hC, h⟩ := ThreeDim.exists_upper
  exact ⟨C, hC, fun q hq c hc =>
    h q hq c (hc _ (ThreeDim.isSymmConvexBody_body (by linarith)))⟩

end BNT
