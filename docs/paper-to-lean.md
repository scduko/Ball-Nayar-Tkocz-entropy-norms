# From the paper to the Lean files

This document accompanies the [README](../README.md). It has three parts:

1. [the supporting lemmas](#1-the-supporting-lemmas-in-the-papers-form) of the paper as Lean
   statements;
2. [the file for each part of the paper](#2-where-each-part-of-the-paper-is);
3. [where the proofs differ from the paper](#3-where-the-proofs-differ-from-the-paper).

Equation, lemma and section numbers refer to [Hexagon 2612.01485v1](https://hexagonmath.org/2612.01485v1). All declarations are in the
namespace `BNT` and all files are under `BNT/`. The notation follows the [statements reference](statements-and-scope.md#notation): `p`, `P₁`,
`P₂` are the section moments `secMoment F 0`, `secMoment F 1`, `secMoment F 2`, and

| Paper | Lean |
| --- | --- |
| `m = P₁/p` | `condMean p P₁` |
| `M = P₂ − P₁²/p` | `centMoment p P₁ P₂` |
| `a = −p'/p` | `logSlope p` |
| `B = −M'/p` | `momSlope p P₁ P₂` |
| `L(r) = (1/r) ∫₀^r s a(s) ds` | `avgDrop (logSlope p) r` |
| `B − 2bd + L'b²`, with `d = m' − m/r`, `L' = a − L/r` | `localForm p P₁ P₂ r b` |
| `(x − 3/2)₊ v / r`, with `x = log (p(0)/p(r))`, `v = M(r)/p(r)` | `localRemainder p P₁ P₂ r` |

## 1. The supporting lemmas in the paper's form

The proofs of the main theorems use the lemmas of Sections 2–6 in forms adapted to the argument
(see [part 3](#3-where-the-proofs-differ-from-the-paper)). The declarations below give the
paper-form statements and their hypotheses. The [scope notes](statements-and-scope.md#scope)
identify where the paper admits a broader class of regularized pairs.

### Section 2

**Lemma 2.1** (`SecondVariation.lean`). `variationForm q p P₁ P₂` is the right side of (2.1),
`E_w[a B] − Var_w(m')` with `w = p^q / ∫ p^q`.

```lean
theorem BNT.IsRegular.second_variation (hF : IsRegular F) {q : ℝ} (hq : 0 < q) :
    iteratedDeriv 2 (fun t => entropyPow q (lineDensity F t)) 0 =
      q * entropyPow q (lineDensity F 0) *
        variationForm q (secMoment F 0) (secMoment F 1) (secMoment F 2)
```

`IsRegular.second_variation_shear` is the same identity at every `t`, for the sheared pair
`(Z + tY, Y)`, and `IsRegular.exists_hasDerivAt_entropyPow` says that `t ↦ N_q(Z + tY)` is twice
differentiable.

**Positivity of the log-slope** (`Deficit/LogSlopePos.lean`). The paper notes that `a(r) > 0`
for `r > 0`, since otherwise `p` would be constant by real analyticity. The density `p_t` of
`Z + tY` is `secMoment (shear t F) 0`.

```lean
theorem BNT.IsRegular.analyticOnNhd_secMoment_zero (hF : IsRegular F) (t : ℝ) :
    AnalyticOnNhd ℝ (secMoment (shear t F) 0) univ

theorem BNT.IsRegular.logSlope_pos (hF : IsRegular F) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < logSlope (secMoment (shear t F) 0) r
```

### Section 3

**Lemma 3.1** (`WeightedVariance/Equality.lean`, namespace `BNT.Lemma31`). `Hyp p m` collects
the hypotheses of the lemma: `p` is a smooth, positive, even log-concave probability density
whose log-slope `a` is positive on `(0, ∞)` and of at most polynomial growth, and `m` is smooth
and odd with `m`, `m'` of at most polynomial growth. With `w = p^q / ∫ p^q`, `k(r) = m(r)/r`,
`d = m' − k` and `L' = a − L/r`, `varW q p m` is `Var_w(m')` and `bound q p m` is
`2 ∫₀^∞ w (a/L') d² dr`.

```lean
-- (3.2)
theorem BNT.Lemma31.weighted_variance (hq : 0 < q) (h : Hyp p m) : varW q p m ≤ bound q p m

-- the equality case
theorem BNT.Lemma31.weighted_variance_eq_iff (hq : 0 < q) (h : Hyp p m) :
    varW q p m = bound q p m ↔
      ∃ α β : ℝ, ∀ r, 0 < r → m r = r * (α + β * avgDrop (logSlope p) r)

-- (3.5), with r_q the zero of L − 1/q, k_* = k(r_q), ψ = (k − k_*)/(L − 1/q)
theorem BNT.Lemma31.variance_remainder (hq : 0 < q) (h : Hyp p m) {rq : ℝ} (hrq : 0 < rq)
    (hL : avgDrop (logSlope p) rq = 1 / q) :
    bound q p m - varW q p m = (mixMean q p m - secant m rq) ^ 2 + remainder q p m rq
theorem BNT.Lemma31.existsUnique_avgDrop_eq (hq : 0 < q) (h : Hyp p m) :
    ∃! rq : ℝ, 0 < rq ∧ avgDrop (logSlope p) rq = 1 / q
```

`mixMean q p m` is `E_ν k` for the mixing law `dν = −2 r w'(r) dr`, and `remainder q p m rq` is
`∫₀^∞ (T_q/L') L_q² (ψ')² dr` with `T_q = 2 r w L` and `L_q = L − 1/q`. All integrands involved
are shown to be integrable (`integrable_weight_mul_deriv_sq`, `integrableOn_bound`,
`integrableOn_mixMean`, `integrableOn_remainder`).

The hypotheses are satisfied by the standard Gaussian density with `m(z) = z` (`hyp_gauss`), and
by the section data of every regularized pair (`Deficit/LogSlopePos.lean`):

```lean
theorem BNT.IsRegular.lemma31_hyp (hF : IsRegular F) (t : ℝ) :
    Lemma31.Hyp (secMoment (shear t F) 0)
      (condMean (secMoment (shear t F) 0) (secMoment (shear t F) 1))
```

### Section 4

**(3.1) and (4.1).** `IsNiceDensity.hasDerivAt_avgDrop` identifies `a − L/r` with the derivative
`L'`, and `IsNiceDensity.half_logSlope_le_avgDrop_deriv` is `L' ≥ a/2`
(`Deficit/LocalDivided.lean`). The two halves of (4.1), `x/2 ≤ L ≤ x`, are
`SmallDrop.half_drop_le_avgDrop` (`Sharp/SmallDrop/Normalized.lean`) and
`IsNiceDensity.avgDrop_le_drop` (`NiceDensity.lean`), both for an `IsNiceDensity`.

**Lemma 4.2** (`CentralSection.lean`). The hypothesis `hint` is the paper's "finite second moment
on each vertical line".

```lean
theorem BNT.central_section {G : ℝ × ℝ → ℝ} (hlc : IsLogConcave G) (heven : ∀ x, G (-x) = G x)
    (hint : ∀ z, Integrable (fun y => (1 + y ^ 2) * G (z, y))) (z : ℝ) :
    centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) z ≤
      centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) 0
```

**Proposition 4.1** in the divided form (4.2), `B ≥ d²/L' + (x − 3/2)₊ v / r`
(`Deficit/LocalDivided.lean`, `Deficit/LogSlopePos.lean`). For an `IsNiceDensity` it holds at
every radius where `L' > 0`, in particular where `a > 0` (`local_bound_div_of_logSlope_pos`); for
a regularized pair it holds at every radius.

```lean
theorem BNT.local_bound_div (hG : IsNiceDensity G) {r : ℝ} (hr : 0 < r)
    (hL : 0 < logSlope (secMoment G 0) r - avgDrop (logSlope (secMoment G 0)) r / r) :
    (deriv (condMean (secMoment G 0) (secMoment G 1)) r -
          condMean (secMoment G 0) (secMoment G 1) r / r) ^ 2 /
        (logSlope (secMoment G 0) r - avgDrop (logSlope (secMoment G 0)) r / r) +
      localRemainder (secMoment G 0) (secMoment G 1) (secMoment G 2) r ≤
      momSlope (secMoment G 0) (secMoment G 1) (secMoment G 2) r

theorem BNT.IsRegular.local_bound_div (hF : IsRegular F) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    (deriv (condMean (secMoment (shear t F) 0) (secMoment (shear t F) 1)) r -
          condMean (secMoment (shear t F) 0) (secMoment (shear t F) 1) r / r) ^ 2 /
        (logSlope (secMoment (shear t F) 0) r -
          avgDrop (logSlope (secMoment (shear t F) 0)) r / r) +
      localRemainder (secMoment (shear t F) 0) (secMoment (shear t F) 1)
        (secMoment (shear t F) 2) r ≤
      momSlope (secMoment (shear t F) 0) (secMoment (shear t F) 1)
        (secMoment (shear t F) 2) r
```

The undivided form, valid for every shift `b` and also where `L' = 0`, is the bound (5.6) on the
quadratic form (`Deficit/LocalRemainder.lean`):

```lean
theorem BNT.local_bound_remainder {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G) {r : ℝ} (hr : 0 < r)
    (b : ℝ) :
    localRemainder (secMoment G 0) (secMoment G 1) (secMoment G 2) r ≤
      localForm (secMoment G 0) (secMoment G 1) (secMoment G 2) r b
```

### Section 5

**(5.2), Lemma 5.2 and (5.9)** (`Deficit/NormalizedBounds.lean`).

```lean
-- (5.2): σ''(0) = det Σ / σ(0)³ > 0
theorem BNT.sigma_curvature (hF : IsEvenLogConcaveDensity F) :
    iteratedDeriv 2 (fun t => stdDev (lineDensity F t)) 0 =
      (planarMoment F 2 0 * planarMoment F 0 2 - planarMoment F 1 1 ^ 2) /
        stdDev (lineDensity F 0) ^ 3 ∧
    0 < iteratedDeriv 2 (fun t => stdDev (lineDensity F t)) 0

-- Lemma 5.2, (5.8): p(r)³/12 ≤ M(r) ≤ M(0) ≤ 1/2 and σ''(0) ≤ 12^{3/2} π²/16 under (5.3)
theorem BNT.normalized_bounds (hF : IsEvenLogConcaveDensity F) (hc : Continuous F)
    (hp : secMoment F 0 0 = 1) (hF0 : F (0, 0) = 1) (r : ℝ) :
    secMoment F 0 r ^ 3 / 12 ≤ centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) r ∧
    centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) r ≤
      centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) 0 ∧
    centMoment (secMoment F 0) (secMoment F 1) (secMoment F 2) 0 ≤ 1 / 2 ∧
    iteratedDeriv 2 (fun t => stdDev (lineDensity F t)) 0 ≤ (12 : ℝ) ^ (3 / 2 : ℝ) * π ^ 2 / 16

-- (5.9): a probability density bounded by Λ has E|W − b| ≥ 1/(4Λ) and E(W − b)² ≥ 1/(12Λ²)
theorem BNT.density_cap (b : ℝ) (hΛ : 0 < Λ) (hg0 : ∀ y, 0 ≤ g y) (hgΛ : ∀ y, g y ≤ Λ)
    (hg : Integrable g) (h1 : ∫ y, g y = 1) (hg2 : Integrable fun y => (y - b) ^ 2 * g y) :
    1 / (4 * Λ) ≤ ∫ y, |y - b| * g y ∧ 1 / (12 * Λ ^ 2) ≤ ∫ y, (y - b) ^ 2 * g y
```

**Proposition 5.1 and (5.5)** (`BestConst/Regularized.lean`). The normalization (5.3) is
reached by scaling the two coordinates, which changes the Gaussian summand, so the proposition
is stated for the class `IsRegularized` of invertible linear images of the pairs in `IsRegular`.
`mapDensity A F` is the density of the image under `A` (`map_withDensity_mapDensity`), and the
class is closed under shears and invertible linear maps (`IsRegularized.shear`,
`IsRegularized.mapDensity`).

```lean
theorem BNT.isDeficitConst_iff_curvature {q c : ℝ} (hq : 0 < q) :
    IsDeficitConst q c ↔
      ∀ F : ℝ × ℝ → ℝ, IsRegularized F → secMoment F 0 0 = 1 → F (0, 0) = 1 →
        c * iteratedDeriv 2 (fun t => stdDev (lineDensity F t)) 0 ≤
          iteratedDeriv 2 (fun t => entropyPow q (lineDensity F t)) 0

-- (5.5): C_q is the infimum of N_q''(0)/σ''(0) over normalized pairs in `IsRegularized`
theorem BNT.isGLB_curvatureRatios {q : ℝ} (hq : 0 < q) :
    IsGLB (curvatureRatios q) (bestConst q)
theorem BNT.bestConst_eq_sInf_curvatureRatios {q : ℝ} (hq : 0 < q) :
    bestConst q = sInf (curvatureRatios q)
```

`IsRegularized.normalized_bounds` is Lemma 5.2 for this class, and
`IsRegularized.exists_hasDerivAt_entropyPow` gives the two derivatives of `N_q`. The form of
Proposition 5.1 used for the main theorems is the line-convexity form
`isDeficitConst_iff_isCurvatureConst` in the [statements reference](statements-and-scope.md).

**(5.1), (5.6), (5.7) and (5.10).** These are steps of the proof of the deficit bound:

* `varGap_ge` (`Deficit/VarGapRemainder.lean`) is (5.1) with a remainder kept, the first
  inequality of (5.7): if a continuous `ρ ≥ 0` satisfies `ρ ≤ B − 2bd + L'b²` for all `b`, then
  `I · 2 ∫₀^∞ p^q a ρ ≤ I² (E_w[aB] − Var_w(m'))`, with `I = ∫ p^q`.
* `integrated_remainder` (`Deficit/Integrated.lean`) is the lower bound of (5.7) for the
  integral of the remainder of (5.6).
* `IsRegular.convexOn_entropyPow_sub_stdDev` (`Deficit/Regular.lean`) is the resulting convexity
  of `N_q − c_q σ` along lines, with the constant `c_q` of (5.10), and
  `deficitConst_le_bestConst` is `c_q ≤ C_q`.

### Section 6

Lemmas 6.1 and 6.2 are proved in scale-invariant form, for densities that need not satisfy the
normalization (5.3). Under (5.3), that is `p(0) = F(0,0) = 1`, the factors `p(0)³/G(0)²` and
`p(0)²/G(0)²` below are `1` and the statements are the paper's.

**Lemma 6.1** (`Sharp/MomentLoss.lean`): `M(0) − M(r) ≳ (1 − p(r))²` when `p(r) ≥ 1/2`.

```lean
theorem BNT.moment_loss : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ G : ℝ × ℝ → ℝ, IsNiceDensity G → ∀ r : ℝ,
    secMoment G 0 0 / 2 ≤ secMoment G 0 r →
    c₀ * (secMoment G 0 0 ^ 3 / G 0 ^ 2) * (1 - secMoment G 0 r / secMoment G 0 0) ^ 2 ≤
      centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) 0 -
        centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) r
```

**Lemma 6.2** (`Sharp/SmallDrop.lean`): the remainder satisfies `R_F(x) ≳ x²` for `0 < x ≤ 1/2`.
Here it is stated in the variable `r`, with `x = log (p(0)/p(r))`, as a lower bound for the
quadratic form of Proposition 4.1 at every shift `b`.

```lean
theorem BNT.small_drop : ∃ c : ℝ, 0 < c ∧ ∀ G : ℝ × ℝ → ℝ, IsNiceDensity G → ∀ r : ℝ, 0 < r →
    Real.log (secMoment G 0 0 / secMoment G 0 r) ≤ 1 / 2 → ∀ b : ℝ,
    c * (secMoment G 0 0 ^ 2 / G 0 ^ 2) * Real.log (secMoment G 0 0 / secMoment G 0 r) ^ 2 / r ≤
      localForm (secMoment G 0) (secMoment G 1) (secMoment G 2) r b
```

### Section 8

**Lemma 8.2** (`Planar/SquareComparison.lean`), for a normalized half-chord function `ℓ` on
`[0, R]`: concave, nonincreasing, `ℓ(0) = 1`, `ℓ(R) = 0`, `∫₀^R ℓ = 1`. In these coordinates
`A_q = ∫₀^R ℓ^q`, `N_q(Z)/2 = chordPow q R ℓ` and `3 Var Z = 3 ∫₀^R r² ℓ(r) dr`, and
`N_q(U + tV)/2 = Square.pow q t`, `3 Var (U + tV) = 1 + t²` for the square.

```lean
-- A_q ∈ [1, 2/(1+q)], so t = (A_q − 1)/λ_q ∈ [0, 1], and Var (U + tV) ≤ Var Z
theorem BNT.square_comparison {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (hR : 0 < R)
    (hconc : ConcaveOn ℝ (Icc 0 R) ℓ) (hanti : AntitoneOn ℓ (Icc 0 R)) (h0 : ℓ 0 = 1)
    (hR0 : ℓ R = 0) (hint : ∫ r in (0 : ℝ)..R, ℓ r = 1) :
    1 ≤ ∫ r in (0 : ℝ)..R, ℓ r ^ q ∧ ∫ r in (0 : ℝ)..R, ℓ r ^ q ≤ 2 / (1 + q) ∧
      1 + (((∫ r in (0 : ℝ)..R, ℓ r ^ q) - 1) / Square.lam q) ^ 2 ≤
        3 * ∫ r in (0 : ℝ)..R, r ^ 2 * ℓ r

-- N_q(U + tV) = N_q(Z) for this t
theorem BNT.square_pow_eq_chordPow {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (R : ℝ) (ℓ : ℝ → ℝ) :
    Square.pow q (((∫ r in (0 : ℝ)..R, ℓ r ^ q) - 1) / Square.lam q) = chordPow q R ℓ
```

`planarConst_le_chord` is the consequence used for Theorem 8.1: the right side of (8.6) is at
least `min Γ_q`. The half-chord function of a chord body is put in this normalized form in
`Planar/Polygon/Normalize.lean`.

## 2. Where each part of the paper is

A directory stands for all files in it.

| Paper | Lean files | Content |
| --- | --- | --- |
| basic definitions | `Defs.lean` | `IsLogConcave`, `entropyPow`, `lineDensity`, `IsEvenLogConcaveDensity`, `shear` |
| §1, deduction of the conjecture | `Main.lean`, `Scaling.lean` | the triangle inequality from convexity of `t ↦ N_q(Z + tY)` for the pair `(Z, Y − Z)`; scaling `N_q(2X) = 2 N_q(X)` |
| Prékopa's theorem | `Prekopa.lean` | 1D Brunn–Minkowski, Prékopa–Leindler, log-concavity of marginals |
| marginals | `Marginal.lean`, `LogConcave1D.lean` | shears preserve the hypotheses; line densities are even log-concave densities with exponential tails |
| §2, section quantities | `Sections.lean` | section moments, `m`, `M`, `a`, `B`, the second-variation expressions |
| §2, regularized pairs | `Gaussian.lean`, `Kernel.lean`, `RegularDefs.lean`, `RegularBasic.lean`, `RegularBasic/`, `RegularMoments.lean`, `RegularMoments/`, `Regular.lean` | Gaussian convolutions of compactly supported seeds and the bounds that justify differentiation |
| §2, `a(r) > 0` | `Deficit/MixtureAnalytic.lean`, `Deficit/LogSlopePos.lean` | real analyticity of `p`; positivity of the log-slope; (4.2) and the hypotheses of Lemma 3.1 for regularized pairs |
| §2, Lemma 2.1 (form used) | `VariationIdentity.lean`, `EntropyCalculus.lean` | the second variation as an identity between integrals of section quantities; differentiating `N_q` along a family of densities |
| Lemma 2.1, (2.1) | `SecondVariation.lean` | `N_q''(0) = q N_q(0) (E_w[aB] − Var_w(m'))` for `IsRegular` pairs |
| §3, Lemma 3.1 (form used) | `WeightedVariance.lean`, `WeightedVariance/Lintegral.lean` | weighted variance bound for the conditional mean |
| Lemma 3.1, (3.1)–(3.5), equality | `WeightedVariance/Equality.lean`, `WeightedVariance/Equality/` | the lemma as printed: total variance (3.3), tail identity (3.4) in differentiated form (`Lemma31.Hyp.tail_hasDerivAt`), remainder identity (3.5), equality case |
| §4, section quantities | `NiceDensity.lean` | the class `IsNiceDensity`; regularity of section moments; `L ≤ x` of (4.1); (4.3) |
| §4.2, Lemma 4.2 | `CentralSection.lean` | the centered second moment of sections is maximal at the central section |
| §4.3 | `MovingInterval.lean`, `MovingInterval/` | moving an interval across the origin |
| §4.4 | `TangentComparison.lean`, `TangentComparison/` | comparison with the central section |
| Prop. 4.1 (form used) | `LocalBound.lean` | the local bound in undivided form, without remainder |
| Prop. 4.1, (5.6) | `Deficit/LocalRemainder.lean` | the undivided form with its remainder `(x − 3/2)₊ v / r`, for every shift `b` |
| Prop. 4.1, (4.2), (3.1) | `Deficit/LocalDivided.lean` | the divided form `B ≥ d²/L' + (x − 3/2)₊ v / r`; `L' = dL/dr ≥ a/2` |
| (5.1) | `VarGap.lean`, `VarGap/` | nonnegativity of the second variation |
| §5, convexity for regularized pairs | `RegularConvexity.lean` | `IsRegular.convexOn_entropyPow`: `t ↦ N_q(Z + tY)` is convex for `IsRegular` pairs |
| §5, removing the regularization | `Approximation.lean`, `Approximation/`, `Convexity.lean` | truncation, Gaussian smoothing and passage to the limit |
| §5, definitions for the deficit | `Deficit/Defs.lean` | `stdDev`, `c_q`, `N_∞`, planar moments |
| (5.1) with remainder, (5.7) first inequality | `Deficit/VarGapRemainder.lean` | the second variation dominates the integrated remainder |
| (5.7) | `Deficit/Integrated.lean` | lower bound for the integrated remainder |
| Lemma 5.2, (5.2), (5.8) | `Deficit/Determinant.lean` | `F(0) √det Σ ≤ π/4` and the moment identities for `σ(Z + tY)` |
| (5.9), proof of Lemma 5.2 | `Deficit/DensityBounds.lean` | second moments of bounded functions; `p(0)² E Z² ≤ 1/2`, `1/p(0) ≤ N_q`, continuity at the origin |
| (5.2), Lemma 5.2, (5.8), (5.9) as printed | `Deficit/NormalizedBounds.lean` | `σ''(0) = det Σ/σ(0)³`; the normalized bounds; the density cap with constants `1/4` and `1/12` |
| (5.10), proof of Theorem 1.1 | `Deficit/Calculus.lean`, `Deficit/Regular.lean` | `N_q − c_q σ` is convex along lines for `IsRegular` pairs |
| (1.3), (5.4), strictness | `Deficit.lean` | the deficit bound and the strict inequalities for planar pairs |
| `q = ∞` | `Infinity.lean` | `‖p‖_∞ = p(0)`, `N_q → N_∞`, the triangle inequality at `q = ∞` |
| Prékopa in `ℝⁿ` | `HigherDim/Projection.lean` | surjective linear images of `X` have even log-concave densities |
| reduction to the plane | `HigherDim/Planar.lean`, `HigherDim/OneDim.lean` | planar marginals of `(⟪u, X⟫, ⟪v, X⟫)`; the collinear case |
| Theorem 1.1 | `HigherDim.lean`, `HigherDim/StrictConvex.lean` | the entropy norms, deficit, equality cases, and the strictly convex unit balls used for Theorem 1.3 |
| translation to the center | `HigherDim/Center.lean`, `BestConst/Translate.lean` | `N_q`, `N_∞`, `σ` are translation invariant; Theorem 1.1 for a density symmetric about a point; deficit constants of translated laws and bodies |
| best constants, definitions | `BestConst/Defs.lean` | `LineConvex`, `IsCurvatureConst`, `IsDeficitConst`, `C_q`, symmetric convex bodies, `C_{q,n}^unif` |
| Prop. 5.1, line-convexity form, sufficiency | `BestConst/Generic.lean` | curvature along lines ⟹ deficit bound in every dimension; the collinear case |
| Prop. 5.1, line-convexity form, necessity | `BestConst/Bridge.lean`, `BestConst/Bridge/` | planar densities as laws on `ℝ²`; uniform densities under linear maps; planar bodies |
| best constants as infima | `BestConst/Ratios.lean` | `C_q` and `C_{q,n}^unif` are the infima of the ratios `Δ_N/Δ_σ` |
| Prop. 5.1 as printed, (5.3), (5.5) | `BestConst/Regularized.lean`, `BestConst/Regularized/` | linear images of regularized pairs; the normalized second-derivative criterion; `C_q = inf N_q''(0)/σ''(0)` |
| §7, monotonicity in the dimension | `BestConst/Product.lean` | `K ↦ K × [-1,1]`, so `C_{q,n+1}^unif ≤ C_{q,n}^unif` |
| (5.3) | `Sharp/Scaling.lean` | rescaling to `p(0) = F(0,0) = 1` |
| Lemma 6.1 | `Sharp/MomentLoss.lean`, `Sharp/MomentLoss/` | loss of mass forces loss of second moment |
| Lemma 6.2, (4.1) | `Sharp/SmallDrop.lean`, `Sharp/SmallDrop/` | the remainder `R_F(x) ≳ x²` for a small logarithmic drop; `x/2 ≤ L` |
| §6, lower bound of Theorem 1.2 | `Sharp/LowerBound.lean`, `Sharp/LowerBound/` | `c₁ q/(1+q)³` is a curvature constant |
| §7.1, (7.1), (7.2); `t_q` of Theorem 8.1 | `Square/Defs.lean`, `Square/Density.lean`, `Square/Gamma.lean`, `Square/Upper.lean`, `Square/PaperForm.lean` | trapezoid densities of the square, `Γ_q` and its minimum, `C_{q,2}^unif ≤ min Γ_q`, failure at `q = ∞` |
| §7.2 | `ThreeDim.lean`, `ThreeDim/` | the body `K_q` and `C_{q,3}^unif ≲ q⁻²` |
| §8.1, (8.2)–(8.3) | `Planar/ChordBody.lean`, `Planar/ChordBody/`, `Planar/ChordVariation.lean`, `Planar/ChordVariation/` | chord bodies and the covariance identity for the second variation |
| §8.2, (8.4) | `Planar/ChordBound.lean` | the chord bound via Chebyshev's inequality |
| §8.3, Meckes' bound | `Planar/Defs.lean`, `Planar/Meckes.lean`, `Planar/Meckes/` | `det Σ ≤ \|K\|²/144` for symmetric polygons by vertex removal |
| §8.4, Lemma 8.2 | `Planar/SquareComparison.lean`, `Planar/SquareComparison/` | comparison of a chord profile with the square |
| §8.4, (8.6), polygons | `Planar/Polygon.lean`, `Planar/Polygon/` | curvature bound for chord bodies; sheared polygons are chord bodies off finitely many shears; gluing |
| Theorem 8.1, lower bound | `Planar/Main.lean`, `Planar/Approx/` | approximation by inscribed polygons; all centrally symmetric planar bodies |
| Theorems 1.2 and 8.1 | `OptimalOrder.lean` | the best constants and their order |
| (1.4), Theorem 1.3 | `CrossSection.lean`, `CrossSection/General.lean` | section volumes, cross-section bodies; arbitrary centers; (1.4) for bounded Borel sets of positive volume, including the geometric mean |
| §9 | `Examples/Triangle.lean`, `Examples/Exponential.lean`, `Examples/Exponential/`, `Examples/Gaussian.lean`, `Examples/PaperForm.lean` | the three examples; the first two also as statements about the triangle deficit |

## 3. Where the proofs differ from the paper

### Different arguments

* **Lemma 3.1.** The paper bounds `Var_ν(k)` by an integration by parts with the factorization
  `k − k_* = L_q ψ`. The version used for the main theorems (`weighted_variance_core`) instead
  uses the Cauchy–Schwarz inequality on `[r_q, r]` and Tonelli's theorem, all in terms of lower
  Lebesgue integrals of nonnegative functions on `(0, ∞)`, so that no boundary terms appear. It
  is Lemma 3.1 fused with Proposition 4.1: its hypothesis is that the quadratic form
  `B − 2b(m' − m/r) + (a − L/r) b²` is nonnegative for every `b`, and its conclusion is
  `∃ c, ∫ w (m' − c)² ≤ ∫ w a B`. This gives (5.1) directly, so (3.2) does not appear on that
  route. It needs `a` continuous, nonnegative and nondecreasing on `[0, ∞)` and positive at some
  point (not `a > 0` on all of `(0, ∞)`). The lemma as printed, with the identity (3.5) and the
  equality case, is proved separately along the paper's route (`BNT.Lemma31`): the mixing law `ν`
  is not built as a measure but used through its density `−2 r w'`, the integration by parts
  behind (3.5) is carried out separately on `(0, r_q)` and `(r_q, ∞)`, and the integrability of
  the remainder integrand comes from its nonnegativity.
* **§4.4, tangent comparison.** The paper uses that `log H_±` lies below its tangent plane at
  `(r, 0)`. The formalization only uses this along the segment `s ↦ (r − s r, s θ)`, where it
  is the one-variable statement that a log-concave function of `s` lies below its tangent line
  (`segMom` in `TangentComparison/OneSided.lean`).
* **§5, removing the regularization.** The line densities of the approximants converge to those
  of `F` at every continuity point of the (even, log-concave, hence monotone on `[0, ∞)`) line
  densities of `F` and of its truncations. These have only countably many discontinuities, so the
  convergence holds almost everywhere; with a common exponential majorant this gives convergence
  of `N_q` by dominated convergence (`tendsto_entropyPow_regSeq`), and convexity passes to the
  limit (`ConvexOn.of_tendsto`). The deficit bound passes to the limit the same way, using
  convergence of the second moments.
* **(5.7).** The change of variables in the integrated remainder is carried out with an explicit
  antiderivative instead of a substitution.
* **Lemma 5.2.** Lines through the origin are parametrized by slope instead of by angle. This
  avoids a rotation change of variables; the bound uses `∫∫ |y| F(−t y, y) dy dt = 1` and
  `∫ dt / (a + 2bt + ct²) = π / √(ac − b²)`, and gives the same constant `π/4`.
* **Variance of a 1D density.** `p(0)² E Z² ≤ 1/2` for an even log-concave probability density is
  proved by a single-crossing comparison with the Laplace density `p(0) e^{−2 p(0) |z|}`.
* **Lemma 6.1.** Instead of the paper's balanced shifts, the proof uses level coordinates: with
  `A^±(s) = ∫ (±y − s)₊ f(y) dy` the one-sided first moments of a section, `∫ y² f = 4 ∫₀^∞ A`
  for the central section and `2 ∫₀^∞ (A⁺ + A⁻)` in general, and Prékopa's theorem gives
  `A₀((s₊ + s₋)/2)² ≥ A_r⁺(s₊) A_r⁻(s₋)`. So the loss of second moment is four times the
  integral, over levels `λ`, of the nonnegative gap `τ₀(λ) − (τ₊(λ) + τ₋(λ))/2` between the
  inverse functions. Third-order expansions of these inverses at the top level, and the
  quadratic kernel `−36 + 192 s − 180 s²` of the paper, recover the mass loss from this integral.
* **Lemma 6.2.** The matching shift `t` is found by the intermediate value theorem in an explicit
  interval, and all constants are explicit (`b₀ = 1/4800`).
* **§6, integration.** The remainder is integrated over `0 < x ≤ 1/(4(1+q))` with a continuous
  cut-off `ψ(x) = (min(x, 1/2 − x))₊²`, since the second-variation bound needs a continuous
  remainder.
* **§7.2.** The paper bounds `N_q` above by `U_q(t) = N_q(0) (H(t)/H(0))^{q/(1−q)}` with
  `H(t) = E p^{q−1}(Z + tY)`, and compares second derivatives at `0`. The formalization
  differentiates nothing: since `N_q − cσ` is convex and even in `t`,
  `c (σ(t) − σ(0)) ≤ N_q(t) − N_q(0)` for every `t`, and the tangent-line inequality
  `p_t^q ≥ p^q + q p^{q−1} (p_t − p)` (the same test function `p^{q−1}`) with an explicit
  pointwise lower bound for `p_t` bounds the right side by a multiple of `t²/q²`. This gives
  `C = 212992 e¹²`.
* **§8.2.** The paper proves `Var_w(m') ≤ Var_w(|ℓ'|)` from the pairwise bound
  `|m'(s) − m'(r)| ≤ ||ℓ'(s)| − |ℓ'(r)||`. The formalization folds the integrals onto `[0, R]` and
  applies Chebyshev's integral inequality to the monotone slopes `a(−z)` and `a(z)`
  (`Planar/ChordBound.lean`).
* **Lemma 8.2** is proved for an arbitrary concave nonincreasing chord profile, not only for
  piecewise linear ones: the integration by parts on the affine pieces is replaced by a
  two-crossing argument (a function with vanishing zeroth and first moments whose positivity set
  is an interval has nonnegative integral against the difference of a concave function and its
  chord through the two sign changes).
* **Section 9, exponential example.** Instead of a second derivative at `t = 0`, the proof uses
  the tangent-line inequality `p_t^q ≥ (1−q) p_0^q + q p_0^{q−1} p_t`, two Gamma integrals, and
  an explicit one-variable inequality, valid for `0 < t ≤ (q−2)/(12(q−1))`. At `q = ∞` it
  compares `p_{1/2}(1) = e^{−2/3} − e^{−2}` with `‖p_0‖_∞ = e^{−1}`.

### Different formulation or generality

* **Regularization.** A pair in `IsRegular` is the Gaussian convolution, with isotropic variance
  `σ²`, of a bounded even log-concave density supported in a box. To approximate a general
  density `F`, the paper conditions on the disk of radius `j` and adds Gaussian noise of variance
  `j⁻²`. The Lean approximants are the normalized truncations `min (F, j) · 1_{[-j,j]²}` convolved
  with Gaussians of standard deviation `1/(j+1)`: they also cap the height, and use a box in place
  of the disk.
* **Lemma 2.1** is used as an identity between integrals of section quantities
  (`secondVar1_eq`), and the convexity of `t ↦ N_q` is deduced from the sign of the second
  derivative (`GoodFamily.convexOn_entropyPow`). With `I = ∫ p^q`, `varGap = I² · (E_w[aB] −
  Var_w(m'))`, `secondVar1 = q · varGap`, and `N_q'' = (N_q / I²) · q · varGap`; the identity
  (2.1) itself is `IsRegular.second_variation`.
* **`q = ∞`.** As in the paper, the statements at `q = ∞` are limits of those at finite `q`. The
  formalization proves `‖p‖_∞ = p(0)` for an even log-concave density and `N_q → 1/p(0)`
  directly, instead of the paper's general `‖p‖_q → ‖p‖_∞` argument; both the triangle
  inequality and the convexity of `t ↦ N_∞(Z + tY)` pass to the limit.
* **`ℝⁿ`.** The density of `⟪v, X⟫` is defined as a Radon–Nikodym derivative, so it is only
  determined almost everywhere; `N_q`, `N_∞` and `σ` are shown to be invariant under a.e. changes
  of the density. Collinear pairs `u, v` are handled through homogeneity together with
  `c_q σ ≤ σ ≤ 1/p(0) ≤ N_q`.
* **Best constants.** `C_q` and `C_{q,n}^unif` are defined as the largest admissible constants
  in (1.3) rather than as infima of ratios; the two agree, and the suprema are attained (see the
  [statements reference](statements-and-scope.md)). The main theorems use the line-convexity form of Proposition 5.1, which holds for
  every real `c` (`isDeficitConst_iff_isCurvatureConst`), including the collinear case
  `c σ(u) ≤ N_q(u)`, which is derived from convexity along lines for the pair `(Z, Z')` of
  independent copies. The second-derivative form printed in the paper
  (`isDeficitConst_iff_curvature`) is deduced from it.
* **Dimension.** Upper bounds for `C_{q,n}^unif` are transferred from `n = 2` (the square) and
  `n = 3` (the body `K_q`) to all larger `n` by taking the product of a body with `[-1, 1]`.
* **Section 6** is carried out in scale-invariant form, for densities that are not normalized by
  (5.3); the normalization is recovered by the rescaling `(Z, Y) ↦ (αZ, βY)`
  (`IsNiceDensity.exists_normalized`).
* **§8.1.** The covariance identity is proved for *chord bodies*
  `{|x| ≤ R, −g(−x) ≤ y ≤ g(x)}` whose upper boundary `g` is the primitive of a nonincreasing
  slope `a`, rather than for polygons only; no piecewise linearity is used. The lower boundary is
  handled through central symmetry, with a single change of variables `z = x + t g(x)`. In the
  proof of Theorem 8.1 a sheared symmetric polygon is shown to be a chord body for all but
  finitely many shears; the rest of that proof follows the paper.
* **§8.3.** The paper's vertex-motion proof of Meckes' bound is formalized for the convex hull
  of a finite centrally symmetric set, by induction on the number of points: a vertex and its
  opposite are moved parallel to the chord joining their neighbours, which shears two triangles,
  preserves the area and makes `det ∫ x xᵀ` a convex quadratic in the displacement; at an
  endpoint of the admissible interval a vertex becomes redundant. The base case is a
  parallelogram, and the bound is stated without normalizing the area
  (`det_moment_le_of_polygon`; `det_moment_le` is the bound for every centrally symmetric convex
  body, by approximation).
