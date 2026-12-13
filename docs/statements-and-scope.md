# Lean statements and scope

Theorem and equation numbers refer to [Hexagon 2612.01485v1](https://hexagonmath.org/2612.01485v1).

## Notation

Project declarations below use the namespace `BNT`. File names are relative to the BNT source directory.

| Paper | Lean | Defined in |
| --- | --- | --- |
| even log-concave density `F` of `(Z, Y)` on `ℝ²` | `IsEvenLogConcaveDensity F`, `F : ℝ × ℝ → ℝ` | `Defs.lean` |
| density `p_t` of `Z + tY`; density of `(Z + tY, Y)` | `lineDensity F t`; `shear t F` | `Defs.lean` |
| `N_q(p) = exp h_q(p)` for a density `p` on `ℝ` | `entropyPow q p` | `Defs.lean` |
| `N_∞(p) = 1/‖p‖_∞` | `entropyPowTop p` | `Deficit/Defs.lean` |
| standard deviation `σ` of a density on `ℝ` | `stdDev p` | `Deficit/Defs.lean` |
| the constant `c_q` of (5.10) | `deficitConst q` | `Deficit/Defs.lean` |
| even log-concave density of `X` on `E` | `IsEvenLogConcaveDensityOn f`, `f : E → ℝ` | `HigherDim.lean` |
| log-concave density symmetric about `a` | `IsSymmLogConcaveDensityOn g a` | `HigherDim/Center.lean` |
| a density of `⟪v, X⟫` | `projDensity f v` | `HigherDim.lean` |
| `N_{q,X}(v)`, `N_{∞,X}(v)`, `σ_X(v)` | `entropyNorm q f v`, `entropyNormTop f v`, `stdDevNorm f v` | `HigherDim.lean` |
| the deficit bound (1.3) with constant `c` for `X` | `IsDeficitConstFor q c f` | `BestConst/Defs.lean` |
| `C_q`, `C_{q,n}^unif` | `bestConst q`, `bestConstUnif q n` | `BestConst/Defs.lean` |
| centrally symmetric convex body `K`; its uniform density | `IsSymmConvexBody K`; `uniformDensity K` | `BestConst/Defs.lean` |
| the square `[-1,1]²` | `squareBody` in `ℝ × ℝ`, `squareBodyE` in `EuclideanSpace ℝ (Fin 2)` | `Square/Defs.lean` |
| `λ_q`, `Γ_q`, `t_q`, `min Γ_q` | `Square.lam q`, `Square.gamma q`, `Square.tq q`, `planarConst q` | `Square/Defs.lean` |
| `A_u(z)`, `ρ_{𝒞_s K}(u)`, `𝒞_s K` | `sectionVolume K u z`, `crossSectionRadius s K u`, `crossSectionBody s K` | `CrossSection.lean` |
| section mass `p`; uncentered section moments `P₁ = ∫ y F(z,y) dy`, `P₂ = ∫ y² F(z,y) dy` (not named in the paper) | `secMoment F 0`, `secMoment F 1`, `secMoment F 2` | `Sections.lean` |
| `m`, `M`, `a`, `B` | `condMean p P₁`, `centMoment p P₁ P₂`, `logSlope p`, `momSlope p P₁ P₂` | `Sections.lean` |
| `L` | `avgDrop (logSlope p)` | `WeightedVariance.lean` |
| regularized pairs | `IsRegular F`, `IsRegularized F` | `RegularDefs.lean`, `BestConst/Regularized.lean` |

The two basic definitions are

```lean
noncomputable def BNT.entropyPow (q : ℝ) (p : ℝ → ℝ) : ℝ :=
  if q = 1 then Real.exp (∫ z, Real.negMulLog (p z)) else (∫ z, p z ^ q) ^ (1 - q)⁻¹

noncomputable def BNT.lineDensity (F : ℝ × ℝ → ℝ) (t z : ℝ) : ℝ := ∫ y, F (z - t * y, y)
```

with `Real.negMulLog u = -u log u`. Some conventions:

* **Entropy exponential.** `entropyPow` is the paper's `N_q = exp h_q`, which the paper calls the
  entropy exponential. It is not the quantity `e^{2h}/(2πe)` usually called the entropy power;
  the Lean name is kept for brevity.
* **Log-concavity.** `IsLogConcave f` says that `f ≥ 0` and
  `f x ^ (1-θ) * f y ^ θ ≤ f ((1-θ) • x + θ • y)` for all `x`, `y` and `0 ≤ θ ≤ 1`.
  `IsEvenLogConcaveDensity F` adds that `F` is integrable with integral `1` and `F (-x) = F x`;
  `IsEvenLogConcaveDensityOn f` also asks that `f` be measurable.
* **Integrals.** `∫` is the Bochner integral, which Lean defines to be `0` for a function that is
  not integrable. For an even log-concave density `F` the integrals in the statements below are
  integrals of integrable functions: the sections of `F` are integrable
  (`IsEvenLogConcaveDensity.integrable_section`), each `lineDensity F t` is an even log-concave
  probability density (`integrable_lineDensity`, `integral_lineDensity`,
  `lineDensity_isLogConcave`, `lineDensity_even` in the same namespace), and for such a density
  `p` the functions `p^q`, `-p log p` and `z² p` are integrable (`IsLogConcave.integrable_rpow`,
  `IsLogConcave.integrable_negMulLog`, `Det.integrable_sq_mul`).
* **Three regularity classes.** The paper proves its lemmas first for *regularized pairs*.
  `IsRegular F` says that `F` is the convolution of a bounded even log-concave probability
  density supported in a box with an isotropic Gaussian. `IsRegularized F` says that `F` is the
  image of such a density under an invertible linear map of the plane. `IsNiceDensity G`
  (`NiceDensity.lean`) lists the regularity that Section 4 uses: positive, even, log-concave and
  continuous, with Gaussian decay of `G` and of its derivative in the first variable. Every shear
  of an `IsRegular` density is an `IsNiceDensity` (`IsRegular.isNiceDensity_shear`).

## Main statements

### Planar pairs (`Main.lean`, `Convexity.lean`)

The densities of `Z + Y`, `Z` and `Y` are `s ↦ ∫ y, F (s - y, y)`, `z ↦ ∫ y, F (z, y)` and
`y ↦ ∫ z, F (z, y)`.

```lean
theorem BNT.bnt_conjecture (hF : IsEvenLogConcaveDensity F) :
    Real.exp (∫ s, Real.negMulLog (∫ y, F (s - y, y))) ≤
      Real.exp (∫ z, Real.negMulLog (∫ y, F (z, y))) +
        Real.exp (∫ y, Real.negMulLog (∫ z, F (z, y)))

theorem BNT.renyi_triangle (hF : IsEvenLogConcaveDensity F) {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    (∫ s, (∫ y, F (s - y, y)) ^ q) ^ (1 - q)⁻¹ ≤
      (∫ z, (∫ y, F (z, y)) ^ q) ^ (1 - q)⁻¹ + (∫ y, (∫ z, F (z, y)) ^ q) ^ (1 - q)⁻¹

theorem BNT.convexOn_entropyPow_lineDensity (hF : IsEvenLogConcaveDensity F) {q : ℝ}
    (hq : 0 < q) : ConvexOn ℝ univ (fun t => entropyPow q (lineDensity F t))
```

### The deficit bound (`Deficit.lean`)

`stdDev p = √(∫ z² p − (∫ z p)²)`, and `deficitConst q` is the constant (5.10),

```
c_q = 16 q e^{−3(q+3)/2} / (3 π² 12^{3/2} (q+3)²).
```

```lean
theorem BNT.entropyPow_deficit (hF : IsEvenLogConcaveDensity F) {q : ℝ} (hq : 0 < q) :
    deficitConst q * (stdDev (fun z => ∫ y, F (z, y)) + stdDev (fun y => ∫ z, F (z, y)) -
        stdDev (fun s => ∫ y, F (s - y, y))) ≤
      entropyPow q (fun z => ∫ y, F (z, y)) + entropyPow q (fun y => ∫ z, F (z, y)) -
        entropyPow q (fun s => ∫ y, F (s - y, y))

theorem BNT.convexOn_entropyPow_sub_stdDev (hF : IsEvenLogConcaveDensity F) {q : ℝ} (hq : 0 < q) :
    ConvexOn ℝ univ
      (fun t => entropyPow q (lineDensity F t) - deficitConst q * stdDev (lineDensity F t))

theorem BNT.stdDev_add_lt (hF : IsEvenLogConcaveDensity F) :
    stdDev (fun s => ∫ y, F (s - y, y)) <
      stdDev (fun z => ∫ y, F (z, y)) + stdDev (fun y => ∫ z, F (z, y))

theorem BNT.entropyPow_add_lt (hF : IsEvenLogConcaveDensity F) {q : ℝ} (hq : 0 < q) :
    entropyPow q (fun s => ∫ y, F (s - y, y)) <
      entropyPow q (fun z => ∫ y, F (z, y)) + entropyPow q (fun y => ∫ z, F (z, y))

theorem BNT.bnt_conjecture_strict (hF : IsEvenLogConcaveDensity F) :
    Real.exp (∫ s, Real.negMulLog (∫ y, F (s - y, y))) <
      Real.exp (∫ z, Real.negMulLog (∫ y, F (z, y))) +
        Real.exp (∫ y, Real.negMulLog (∫ z, F (z, y)))
```

So for a pair with a density on `ℝ²`, the triangle inequality is strict for every finite `q`.

### The endpoint `q = ∞` (`Infinity.lean`)

`entropyPowTop p = (eLpNorm p ⊤ volume).toReal⁻¹` is `N_∞(p) = 1/‖p‖_∞`.

```lean
theorem BNT.infinity_triangle (hF : IsEvenLogConcaveDensity F) :
    entropyPowTop (fun s => ∫ y, F (s - y, y)) ≤
      entropyPowTop (fun z => ∫ y, F (z, y)) + entropyPowTop (fun y => ∫ z, F (z, y))

theorem BNT.convexOn_entropyPowTop_lineDensity (hF : IsEvenLogConcaveDensity F) :
    ConvexOn ℝ univ (fun t => entropyPowTop (lineDensity F t))
```

```lean
namespace BNT.IsEvenLogConcaveDensity
variable (hF : IsEvenLogConcaveDensity F)

theorem tendsto_entropyPow_atTop (t : ℝ) :
    Tendsto (fun q : ℝ => entropyPow q (lineDensity F t)) atTop
      (𝓝 (entropyPowTop (lineDensity F t)))
```

### Entropy norms on `ℝⁿ` (`HigherDim.lean`)

Throughout, `E` is a finite-dimensional real inner product space, for example
`EuclideanSpace ℝ (Fin n)`, and `X` has density `f : E → ℝ`.

* For `v ≠ 0`, `projDensity f v` is a density of `⟪v, X⟫`, obtained from the Radon–Nikodym
  derivative of its law. At `v = 0` the law is a point mass and the norms use a separate branch.
* `entropyNorm q f v` is `N_{q,X}(v) = N_q(⟪v, X⟫)`, set to `0` at `v = 0`, and
  `entropyNormTop f v` is the same at `q = ∞`.
* `stdDevNorm f v = √Var⟪v, X⟫` is `σ_X(v)`.

```lean
namespace BNT.IsEvenLogConcaveDensityOn
variable (hf : IsEvenLogConcaveDensityOn f)

theorem entropyNorm_pos {q : ℝ} (hq : 0 < q) {v : E} (hv : v ≠ 0) : 0 < entropyNorm q f v
theorem entropyNorm_smul {q : ℝ} (hq : 0 < q) (c : ℝ) (v : E) :
    entropyNorm q f (c • v) = |c| * entropyNorm q f v
theorem entropyNorm_add_le {q : ℝ} (hq : 0 < q) (u v : E) :
    entropyNorm q f (u + v) ≤ entropyNorm q f u + entropyNorm q f v
theorem entropyNorm_deficit {q : ℝ} (hq : 0 < q) (u v : E) :
    deficitConst q * (stdDevNorm f u + stdDevNorm f v - stdDevNorm f (u + v)) ≤
      entropyNorm q f u + entropyNorm q f v - entropyNorm q f (u + v)
theorem entropyNorm_add_eq_iff {q : ℝ} (hq : 0 < q) (u v : E) :
    entropyNorm q f (u + v) = entropyNorm q f u + entropyNorm q f v ↔
      u = 0 ∨ v = 0 ∨ ∃ c : ℝ, 0 < c ∧ v = c • u
theorem strictConvex_entropyNorm_ball {q : ℝ} (hq : 0 < q) :
    StrictConvex ℝ {v : E | entropyNorm q f v ≤ 1}

theorem entropyNormTop_pos {v : E} (hv : v ≠ 0) : 0 < entropyNormTop f v
theorem entropyNormTop_smul (c : ℝ) (v : E) :
    entropyNormTop f (c • v) = |c| * entropyNormTop f v
theorem entropyNormTop_add_le (u v : E) :
    entropyNormTop f (u + v) ≤ entropyNormTop f u + entropyNormTop f v

theorem exists_planar {u v : E} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ F : ℝ × ℝ → ℝ, IsEvenLogConcaveDensity F ∧
      (lawOf f).map (fun x => (⟪u, x⟫_ℝ, ⟪v, x⟫_ℝ)) =
        volume.withDensity fun x => ENNReal.ofReal (F x)
```

`exists_planar` is the reduction to the plane: `(⟪u, X⟫, ⟪v, X⟫)` has an even log-concave
density on `ℝ²`. `planar_laws` identifies the two marginal laws and the law of the sum, and
`planar_eqs` transfers the entropy and standard deviation identities.

### Laws and bodies symmetric about a point

`IsSymmLogConcaveDensityOn g a` (`HigherDim/Center.lean`) says that `g : E → ℝ` is a measurable,
integrable, log-concave density with `g (a - x) = g (a + x)` for all `x`. Translation changes
none of `N_q`, `N_∞`, `σ`, and the translate to the center is even:

```lean
theorem BNT.IsEvenLogConcaveDensityOn.translate_eq (hf : IsEvenLogConcaveDensityOn f)
    (a : E) (q : ℝ) (v : E) :
    entropyNorm q (fun x => f (x - a)) v = entropyNorm q f v ∧
      entropyNormTop (fun x => f (x - a)) v = entropyNormTop f v ∧
      stdDevNorm (fun x => f (x - a)) v = stdDevNorm f v
```

```lean
namespace BNT.IsSymmLogConcaveDensityOn
variable (hg : IsSymmLogConcaveDensityOn g a)

theorem centered : IsEvenLogConcaveDensityOn (fun x => g (x + a))
```

The nine norm, deficit, equality and strict convexity statements of the previous section then
hold verbatim with `hg : IsSymmLogConcaveDensityOn g a` in place of `hf`
(`BNT.IsSymmLogConcaveDensityOn.entropyNorm_add_le`, `entropyNorm_deficit`,
`entropyNorm_add_eq_iff`, `strictConvex_entropyNorm_ball`, `entropyNormTop_add_le`, and so on).

`IsSymmConvexBody K` means that `K` is convex and compact with nonempty interior and `-K = K`,
so the bodies in the statements below are symmetric about the origin. Translating a body changes
neither the deficit constants nor the cross-section body (`BestConst/Translate.lean`,
`CrossSection/General.lean`):

```lean
theorem BNT.IsDeficitConstUnif.vadd {q c : ℝ} {n : ℕ} (h : IsDeficitConstUnif q n c)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsSymmConvexBody K)
    (a : EuclideanSpace ℝ (Fin n)) : IsDeficitConstFor q c (uniformDensity (a +ᵥ K))

theorem BNT.crossSectionBody_vadd (s : ℝ) (K : Set E) (a : E) :
    crossSectionBody s (a +ᵥ K) = crossSectionBody s K
```

### The best constants: Theorems 1.2 and 8.1 (`BestConst/Defs.lean`, `OptimalOrder.lean`)

`IsDeficitConstFor q c f` says that the deficit bound (1.3) holds with constant `c` for the law
with density `f`:

```lean
def BNT.IsDeficitConstFor (q c : ℝ) (f : E → ℝ) : Prop :=
  ∀ u v : E, c * (stdDevNorm f u + stdDevNorm f v - stdDevNorm f (u + v)) ≤
    entropyNorm q f u + entropyNorm q f v - entropyNorm q f (u + v)
```

`IsDeficitConst q c` asks this of every `IsEvenLogConcaveDensityOn f` on every
`EuclideanSpace ℝ (Fin n)`, and `IsDeficitConstUnif q n c` of `uniformDensity K` for every
`IsSymmConvexBody K` in `EuclideanSpace ℝ (Fin n)`. The best constants are defined as suprema of
the admissible constants. They are used for `q > 0`, and `bestConstUnif q n` for `n ≥ 2`.

```lean
noncomputable def BNT.bestConst (q : ℝ) : ℝ := sSup {c | IsDeficitConst q c}
noncomputable def BNT.bestConstUnif (q : ℝ) (n : ℕ) : ℝ := sSup {c | IsDeficitConstUnif q n c}
```

The suprema are attained, a constant is admissible exactly when it is at most the best one, and
the best constants are the paper's infima of the ratios `Δ_N / Δ_σ` over the pairs of directions
with `Δ_σ > 0` (`BestConst/Ratios.lean`; `deficitRatios q` and `uniformDeficitRatios q n` are the
sets of these ratios):

```lean
theorem BNT.isGreatest_bestConst {q : ℝ} (hq : 0 < q) :
    IsGreatest {c | IsDeficitConst q c} (bestConst q)
theorem BNT.isGreatest_bestConstUnif {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {c | IsDeficitConstUnif q n c} (bestConstUnif q n)
theorem BNT.isDeficitConst_iff_le_bestConst {q c : ℝ} (hq : 0 < q) :
    IsDeficitConst q c ↔ c ≤ bestConst q
theorem BNT.isGLB_deficitRatios {q : ℝ} (hq : 0 < q) : IsGLB (deficitRatios q) (bestConst q)
theorem BNT.isGLB_uniformDeficitRatios {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 2 ≤ n) :
    IsGLB (uniformDeficitRatios q n) (bestConstUnif q n)
theorem BNT.deficitConst_le_bestConst {q : ℝ} (hq : 0 < q) : deficitConst q ≤ bestConst q
```

**Theorem 1.2:**

```lean
theorem BNT.optimal_order : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ q : ℝ, 0 < q →
    c₁ * (q / (1 + q) ^ 3) ≤ bestConst q ∧
    (∀ n : ℕ, 3 ≤ n → bestConst q ≤ bestConstUnif q n ∧
      bestConstUnif q n ≤ c₂ * (q / (1 + q) ^ 3)) ∧
    c₁ * (q / (1 + q) ^ 2) ≤ bestConstUnif q 2 ∧ bestConstUnif q 2 ≤ c₂ * (q / (1 + q) ^ 2)

theorem BNT.isGreatest_square {q : ℝ} (hq : 0 < q) :
    IsGreatest {c | IsDeficitConstFor q c (uniformDensity squareBodyE)} (bestConstUnif q 2)
```

**Theorem 8.1.** With `λ_q = (1-q)/(1+q)`, the entropy exponential of `U + tV` for `(U, V)`
uniform on the square and `0 ≤ t ≤ 1` is `2 · Square.pow q t`
(`Square.entropyPow_lineDensity`, (7.1)).

```lean
noncomputable def BNT.Square.pow (q t : ℝ) : ℝ :=
  if q = 1 then Real.exp (t / 2) else (1 + lam q * t) ^ (1 - q)⁻¹
noncomputable def BNT.Square.gamma (q t : ℝ) : ℝ :=          -- Γ_q(t), (7.2)
  2 * √3 * q / (1 + q) ^ 2 * (1 + t ^ 2) ^ (3 / 2 : ℝ) * pow q t ^ (2 * q - 1)
noncomputable def BNT.planarConst (q : ℝ) : ℝ := Square.gamma q (Square.tq q)

theorem BNT.bestConstUnif_two {q : ℝ} (hq : 0 < q) : bestConstUnif q 2 = planarConst q
theorem BNT.Square.isLeast_planarConst {q : ℝ} (hq : 0 < q) :
    IsLeast (Square.gamma q '' Icc 0 1) (planarConst q)
theorem BNT.Square.tq_of_half_le {q : ℝ} (hq : 1 / 2 ≤ q) : tq q = 0
theorem BNT.Square.tq_spec {q : ℝ} (hq : 0 < q) (hq2 : q < 1 / 2) :
    0 < tq q ∧ (2 - q) * tq q ^ 2 + 3 * (1 + q) * tq q = 1 - 2 * q
theorem BNT.bestConstUnif_two_of_half_le {q : ℝ} (hq : 1 / 2 ≤ q) :
    bestConstUnif q 2 = 2 * √3 * q / (1 + q) ^ 2
theorem BNT.bestConstUnif_one_two : bestConstUnif 1 2 = √3 / 2
```

`Square.isLeast_planarConst` says that `planarConst q` is the minimum of `Γ_q` on `[0, 1]`; the
minimizer `Square.tq q` lies in `[0, 1]` (`Square.tq_mem_Icc`, `Square.isMinOn_gamma`).

The ingredients:

```lean
-- Proposition 5.1 in line-convexity form: the deficit bound with constant c ⟺
-- N_q − c σ is convex along lines for every pair in `IsRegular`.
theorem BNT.isDeficitConst_iff_isCurvatureConst {q c : ℝ} (hq : 0 < q) :
    IsDeficitConst q c ↔ IsCurvatureConst q c

-- Section 6: the lower bound C_q ≳ q/(1+q)³.
theorem BNT.exists_isDeficitConst :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ q : ℝ, 0 < q → IsDeficitConst q (c₁ * (q / (1 + q) ^ 3))

-- Section 7.2: the three-dimensional body K_q, with C = 212992 e¹².
theorem BNT.ThreeDim.exists_upper : ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 4 ≤ q → ∀ c : ℝ,
    IsDeficitConstFor q c (uniformDensity (body q)) → c ≤ C / q ^ 2

-- Sections 7.1 and 8: the square, and every centrally symmetric planar convex body.
theorem BNT.Square.le_planarConst {q c : ℝ} (hq : 0 < q)
    (h : IsDeficitConstFor q c (uniformDensity squareBodyE)) : c ≤ planarConst q
theorem BNT.lineConvex_uniformDensity {q : ℝ} (hq : 0 < q) {K : Set (ℝ × ℝ)}
    (hK : IsSymmConvexBody K) : LineConvex q (planarConst q) (uniformDensity K)

-- (7.2): Γ_q is the ratio of the second derivatives of N_q and σ along the square.
theorem BNT.Square.iteratedDeriv_entropyPow_div_stdDev {q : ℝ} (hq : 0 < q) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (fun s => entropyPow q (lineDensity (uniformDensity squareBody) s)) t /
      iteratedDeriv 2 (fun s => stdDev (lineDensity (uniformDensity squareBody) s)) t =
      Square.gamma q t

-- Meckes' bound det Σ ≤ |K|²/144, unnormalized.
theorem BNT.det_moment_le {K : Set (ℝ × ℝ)} (hK : IsSymmConvexBody K) :
    (∫ x in K, x.1 ^ 2) * (∫ x in K, x.2 ^ 2) - (∫ x in K, x.1 * x.2) ^ 2 ≤
      (volume K).toReal ^ 4 / 144

-- C_{q,n+1}^unif ≤ C_{q,n}^unif.
theorem BNT.IsDeficitConstUnif.of_succ {q c : ℝ} {n : ℕ} (h : IsDeficitConstUnif q (n + 1) c) :
    IsDeficitConstUnif q n c
```

At `q = ∞` no positive deficit constant exists, already for the square: `N_∞(U + tV) = 2` for
`0 ≤ t ≤ 1`, while `σ(U + tV)` is strictly convex (`BNT.Square.not_convexOn_entropyPowTop_sub` is
the same fact as a failure of convexity along the line `U + tV`).

```lean
theorem BNT.Square.not_deficit_entropyNormTop {c : ℝ} (hc : 0 < c) :
    ¬ ∀ u v : EuclideanSpace ℝ (Fin 2),
      c * (stdDevNorm (uniformDensity squareBodyE) u + stdDevNorm (uniformDensity squareBodyE) v
          - stdDevNorm (uniformDensity squareBodyE) (u + v)) ≤
        entropyNormTop (uniformDensity squareBodyE) u +
          entropyNormTop (uniformDensity squareBodyE) v -
          entropyNormTop (uniformDensity squareBodyE) (u + v)
```

### Cross-section bodies: Theorem 1.3 (`CrossSection.lean`, `CrossSection/General.lean`)

For a set `K` in `E`, `sectionVolume K u z` is the volume, in the hyperplane `uᗮ`, of the section
`{w ∈ uᗮ | z • u + w ∈ K}`; for a unit vector `u` this is `A_u(z)`. `crossSectionRadius s K u`
is the power mean of order `s` of `A_u(⟪u, X⟫)` for `X` uniform on `K` (the geometric mean at
`s = 0`), and `crossSectionBody s K` is the star body with this radial function.

```lean
theorem BNT.projDensity_uniformDensity_ae (hK : IsSymmConvexBody K) (hu : ‖u‖ = 1) :
    projDensity (uniformDensity K) u =ᵐ[volume] fun z => sectionVolume K u z / (volume K).toReal

theorem BNT.crossSectionRadius_eq (hK : IsSymmConvexBody K) {s : ℝ} (hs : -1 < s)
    (hu : ‖u‖ = 1) :
    crossSectionRadius s K u = (volume K).toReal / entropyNorm (1 + s) (uniformDensity K) u

theorem BNT.crossSectionBody_eq (hK : IsSymmConvexBody K) {s : ℝ} (hs : -1 < s) :
    crossSectionBody s K =
      (volume K).toReal • {v : E | entropyNorm (1 + s) (uniformDensity K) v ≤ 1}

theorem BNT.strictConvex_crossSectionBody (hK : IsSymmConvexBody K) {s : ℝ} (hs : -1 < s) :
    StrictConvex ℝ (crossSectionBody s K)
```

Strict convexity holds for a convex body symmetric about any point. The identity (1.4)
holds for every bounded Borel set of positive volume and every `s > -1`.

```lean
theorem BNT.strictConvex_crossSectionBody_of_symm {K : Set E} (hKc : Convex ℝ K)
    (hKk : IsCompact K) (hKi : (interior K).Nonempty) {a : E} (ha : ∀ x, a + x ∈ K → a - x ∈ K)
    {s : ℝ} (hs : -1 < s) : StrictConvex ℝ (crossSectionBody s K)

theorem BNT.crossSectionRadius_eq_of_symm {K : Set E} (hKc : Convex ℝ K)
    (hKk : IsCompact K) (hKi : (interior K).Nonempty) {a : E} (ha : ∀ x, a + x ∈ K → a - x ∈ K)
    {s : ℝ} (hs : -1 < s) {u : E} (hu : ‖u‖ = 1) :
    crossSectionRadius s K u = (volume K).toReal / entropyNorm (1 + s) (uniformDensity K) u

theorem BNT.crossSectionRadius_eq_of_bounded {K : Set E} (hKm : MeasurableSet K)
    (hKb : Bornology.IsBounded K) (hV : 0 < (volume K).toReal) {s : ℝ} (hs : -1 < s)
    {u : E} (hu : ‖u‖ = 1) :
    crossSectionRadius s K u = (volume K).toReal / entropyNorm (1 + s) (uniformDensity K) u
```

For a bounded Borel set of positive volume, `sectionVolume_rpow_integrable_pos` proves that
the integral of every positive power of its section volume is finite and positive.
`integrableOn_sectionVolume_rpow_of_bounded` and `integrableOn_log_sectionVolume_of_bounded`
give integrability of the defining power and logarithmic means on the set itself.

The means in `crossSectionRadius` are Lean integrals. Their integrands are integrable for every
`s > -1`, so the definition means what it says:

```lean
theorem BNT.integrableOn_sectionVolume_rpow (hK : IsSymmConvexBody K) {s : ℝ} (hs : -1 < s)
    (hu : ‖u‖ = 1) : IntegrableOn (fun x => sectionVolume K u ⟪u, x⟫_ℝ ^ s) K

theorem BNT.integrableOn_log_sectionVolume {K : Set E} (hK : IsSymmConvexBody K) {u : E}
    (hu : ‖u‖ = 1) :
    IntegrableOn (fun x => Real.log (sectionVolume K u ⟪u, x⟫_ℝ)) K
```

### Symmetry and the form of the inequality: Section 9 (`Examples/`)

```lean
-- Triangle with vertices (0,0), (1,0), (0,1): N_q(Z + tY) is constant on 0 < t < 1,
-- so no positive deficit constant is possible without symmetry.
-- `Triangle.const q` is the constant, (2^q/(q+1))^{1/(1−q)} for q ≠ 1 and e^{1/2}/2 for q = 1.
theorem BNT.Triangle.entropyPow_lineDensity {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    entropyPow q (lineDensity (uniformDensity body) t) = const q
theorem BNT.Triangle.not_lineConvex {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    ¬ LineConvex q c (uniformDensity body)

-- (Z, Y) = (E₁ + E₂, E₁ − E₂) for independent exponentials, with the log-concave density
-- e^{-z}/2 on {|y| < z}: the triangle inequality fails for every 2 < q ≤ ∞.
theorem BNT.Exponential.isLogConcave_pair : IsLogConcave pair
theorem BNT.Exponential.not_convexOn_entropyPow {q : ℝ} (hq : 2 < q) :
    ¬ ConvexOn ℝ univ (fun t => entropyPow q (lineDensity pair t))
theorem BNT.Exponential.not_convexOn_entropyPowTop :
    ¬ ConvexOn ℝ univ (fun t => entropyPowTop (lineDensity pair t))

-- Gaussian pair (X₀, X₁) with standard marginals and correlation −1/2; `pair` is the density
-- of (X₀, X₁ − X₀), so `lineDensity pair t` is the density of (1−t) X₀ + t X₁:
-- h_q((1−t) X₀ + t X₁) = h_q(X₀) + ½ log(1 − 3t(1−t)) is not convex on [0, 1].
theorem BNT.GaussianExample.isEvenLogConcaveDensity_pair : IsEvenLogConcaveDensity pair
theorem BNT.GaussianExample.log_entropyPow_lineDensity {q : ℝ} (hq : 0 < q) (t : ℝ) :
    Real.log (entropyPow q (lineDensity pair t)) =
      Real.log (entropyPow q (lineDensity pair 0)) + 1 / 2 * Real.log (1 - 3 * t * (1 - t))
theorem BNT.GaussianExample.not_convexOn_entropy {q : ℝ} (hq : 0 < q) :
    ¬ ConvexOn ℝ (Icc 0 1) (fun t => Real.log (entropyPow q (lineDensity pair t)))
theorem BNT.GaussianExample.not_convexOn_entropyTop :
    ¬ ConvexOn ℝ (Icc 0 1) (fun t => Real.log (entropyPowTop (lineDensity pair t)))
```

The first two examples are also stated in terms of the triangle inequality
(`Examples/PaperForm.lean`): the triangle example as the paper prints it, through the triangle
deficit, and the exponential example as an explicit failure of the triangle inequality at
`Z + tY`, `Z − tY` for some `0 < t < 1`. If `(Z, Y)` has density `F`, then
`(Z + sY) + (Z + tY)` has density `z ↦ p_m(z/2)/2` with `m = (s+t)/2`
(`map_add_lines_withDensity`), which is the third density in each statement.

```lean
-- Triangle: at (1, s), (1, t) the deficit of N_q vanishes and the deficit of σ is positive.
theorem BNT.Triangle.entropyPow_add_eq {q : ℝ} (hq : 0 < q) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    entropyPow q (lineDensity (uniformDensity body) s) +
        entropyPow q (lineDensity (uniformDensity body) t) =
      entropyPow q (fun z =>
        (1 / 2 : ℝ) * lineDensity (uniformDensity body) ((s + t) / 2) ((1 / 2) * z))
theorem BNT.Triangle.stdDev_add_gt {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hst : s ≠ t) :
    stdDev (fun z =>
        (1 / 2 : ℝ) * lineDensity (uniformDensity body) ((s + t) / 2) ((1 / 2) * z)) <
      stdDev (lineDensity (uniformDensity body) s) +
        stdDev (lineDensity (uniformDensity body) t)

-- Exponentials: N_q(Z_t) + N_q(Z_{-t}) < N_q(Z_t + Z_{-t}) for some 0 < t < 1.
theorem BNT.Exponential.exists_entropyPow_add_lt {q : ℝ} (hq : 2 < q) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    entropyPow q (lineDensity pair t) + entropyPow q (lineDensity pair (-t)) <
      entropyPow q (fun z => (1 / 2 : ℝ) * lineDensity pair 0 ((1 / 2) * z))
theorem BNT.Exponential.exists_entropyPowTop_add_lt : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    entropyPowTop (lineDensity pair t) + entropyPowTop (lineDensity pair (-t)) <
      entropyPowTop (fun z => (1 / 2 : ℝ) * lineDensity pair 0 ((1 / 2) * z))
```

## Scope

The project covers Theorems 1.1, 1.2, 1.3 and 8.1, the three explicit examples of Section 9,
Lemmas 2.1, 3.1, 4.2, 5.2, 6.1, 6.2 and 8.2, and Propositions 4.1 and 5.1. The supporting
statements are displayed in [paper-to-Lean guide](paper-to-lean.md).

### Stated differently from the paper

* **Regularized pairs.** The Lean classes are smaller than the paper's. In `IsRegular` the
  compactly supported summand has a bounded density on a box and the Gaussian is isotropic;
  `IsRegularized` adds all invertible linear images. The paper also allows a compactly supported
  summand concentrated on a line or at a point. Consequently:
  * Lemma 2.1 and the positivity `a(r) > 0` are proved for `IsRegular`. Proposition 4.1 is proved
    for every shear of an `IsRegular` pair and for `IsNiceDensity`; for `IsNiceDensity` the
    divided form (4.2) is stated at the radii where `L' > 0`.
  * In the paper's form of Proposition 5.1 (`isDeficitConst_iff_curvature`) the curvature
    condition ranges over `IsRegularized`. So sufficiency is proved from a weaker hypothesis than
    the paper's, necessity is proved only for the pairs in `IsRegularized`, and the infimum in
    (5.5) is over `IsRegularized`.
  * Lemmas 6.1 and 6.2 are stated in scale-invariant form for `IsNiceDensity`. That `IsRegularized`
    implies `IsNiceDensity` is not proved; Section 6 is applied to shears of `IsRegular` pairs.
  * Lemma 5.2 is proved for every continuous even log-concave density, which includes the paper's
    class. The identity (5.2) for `σ''(0)` is proved for even log-concave densities; the paper
    states it for any pair with finite second moments and positive definite covariance.

  The main theorems are not affected: they are stated for arbitrary even log-concave densities.
* **Symmetry about the origin.** `IsEvenLogConcaveDensityOn` and `IsSymmConvexBody` mean symmetry
  about the origin, and `bestConst`, `bestConstUnif` are defined over such laws and bodies. The
  passage to an arbitrary center is proved separately for Theorem 1.1, for the deficit constants
  and for Theorem 1.3 and (1.4), as displayed above.
* **Equation (1.4).** The radial identity holds for every bounded Borel set of positive volume
  and every real `s > -1`, including `s = 0`.
* **The endpoints.** At `q = ∞` the norm properties, the limit `N_q → N_∞` and the absence of a
  positive deficit constant for the square are proved. The endpoint `q = 0` (where `N_0` is the
  length of the support) is not formalized.

### Not formalized

These are remarks of the paper and connections to other work, not steps of its proofs.

* The description of `N_{∞,X}(u)` as the reciprocal of the integral of `F` over the hyperplane
  `u^⊥`, and with it the link to Busemann's theorem and Ball's extension (Section 1). The
  formalization proves `‖p‖_∞ = p(0)` for the density `p` of a marginal.
* The remark that the square rules out a positive deficit constant at `q = 0` (Sections 1
  and 7.1).
* Li's functional cross-section bodies `𝒞_s(F)` (the remark after Theorem 1.3). The statement
  proved there, that `{v : N_{1+s,X}(v) ≤ 1}` is strictly convex for every centrally symmetric
  log-concave law, is `IsEvenLogConcaveDensityOn.strictConvex_entropyNorm_ball`.
* The statement of Section 9.1 (announced after Theorem 1.2) that for planar uniform laws the
  norm assertion at finite positive orders holds without symmetry. It rests on the relation
  between `𝒞_s K` and the radial mean bodies of Gardner and Zhang and on cited convexity
  theorems, none of which is formalized.
* In Section 9.2, the simplex examples of Gardner–Giannopoulos and Brehm, and the cited result
  that the unit ball of the planar entropy norm is a polygon exactly for triangles. For the pair
  of exponentials, the value `(2−q)/(3q)` of the second derivative at `t = 0`, the expansion of
  `p_t(1)` at `q = ∞`, and the inequality `N_q(Z_t) < N_q(Z_0)` for all small `t ≠ 0`: the
  displayed theorems assert it for some `0 < t < 1` (the underlying inequality
  `Exponential.rat_rpow_gap` covers `0 < t ≤ (q−2)/(12(q−1))`, and `t = 1/2` is used at
  `q = ∞`).
* In Section 9.3, the value `−3/2` of the second derivative at `t = 0` for the Gaussian pair (the
  formula for `h_q` and the failure of convexity on `[0, 1]` are proved), and the discussion of
  the second conjecture of Ball, Nayar and Tkocz and Luo's counterexamples.
* A few remarks that no proof uses: `N_q` of a uniform law on an interval is its length
  (Section 1); the formula `N_∞(u) = 2 max(|u₁|, |u₂|)` for the square for all `u` (Section 7.1;
  `N_∞(U + tV) = 2` on `[0, 1]` is proved); the closed forms of `p` and `M` for the body of
  Section 7.2; and equality in (8.4) for the sheared square (Section 8.2).
* Section 10 (open questions).
