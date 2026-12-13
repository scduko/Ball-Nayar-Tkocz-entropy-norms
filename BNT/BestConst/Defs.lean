/-
# Best constants in the deficit bound: definitions

* `BNT.LineConvex q c F` : `N_q - c σ` is convex along the line of projections `Z + t Y`, where
  `(Z, Y)` has density `F` on `ℝ²`.
* `BNT.IsCurvatureConst q c` : the line-convexity form of the curvature criterion of
  Proposition 5.1, `LineConvex q c F` for every regularized pair (`IsRegular`).
* `BNT.IsDeficitConstFor q c f` : the deficit bound (1.3) with constant `c` for the law with
  density `f`.
* `BNT.IsDeficitConst q c` : the deficit bound with constant `c` for every centrally symmetric
  log-concave law in every dimension; `BNT.bestConst q` is the best such constant `C_q`.
* `BNT.IsSymmConvexBody K`, `BNT.uniformDensity K` : centrally symmetric convex bodies and their
  uniform densities; `BNT.bestConstUnif q n` is the best constant `C_{q,n}^unif` for uniform laws
  on centrally symmetric convex bodies in `ℝⁿ`.
-/
import BNT.HigherDim

open MeasureTheory Real Set
open scoped InnerProductSpace

namespace BNT

/-- `N_q - c σ` is convex along the line of projections `Z + t Y`, where `(Z, Y)` has density
`F`. -/
def LineConvex (q c : ℝ) (F : ℝ × ℝ → ℝ) : Prop :=
  ConvexOn ℝ univ (fun t => entropyPow q (lineDensity F t) - c * stdDev (lineDensity F t))

/-- The line-convexity form of the curvature criterion of Proposition 5.1: `N_q - c σ` is convex
along the line of projections of every regularized pair (`IsRegular`). The paper's form, with
second derivatives at `0` of normalized pairs, is `isDeficitConst_iff_curvature`. -/
def IsCurvatureConst (q c : ℝ) : Prop := ∀ F : ℝ × ℝ → ℝ, IsRegular F → LineConvex q c F

/-- The deficit bound (1.3) with constant `c` for the law with density `f`:
`Δ_N(u, v) ≥ c Δ_σ(u, v)` for all `u, v`. -/
def IsDeficitConstFor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (q c : ℝ) (f : E → ℝ) : Prop :=
  ∀ u v : E, c * (stdDevNorm f u + stdDevNorm f v - stdDevNorm f (u + v)) ≤
    entropyNorm q f u + entropyNorm q f v - entropyNorm q f (u + v)

/-- The deficit bound (1.3) holds with constant `c` for every centrally symmetric log-concave
law in every dimension. -/
def IsDeficitConst (q c : ℝ) : Prop :=
  ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ), IsEvenLogConcaveDensityOn f →
    IsDeficitConstFor q c f

/-- The best constant `C_q` in the deficit bound (1.3), for `q > 0`. (For `q > 0` the set of
admissible constants is nonempty and bounded above and `C_q` is its maximum,
`isGreatest_bestConst`. No statement is made for `q ≤ 0`.) -/
noncomputable def bestConst (q : ℝ) : ℝ := sSup {c | IsDeficitConst q c}

/-- A centrally symmetric convex body: compact, convex, with nonempty interior, and symmetric
about the origin. -/
def IsSymmConvexBody {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (K : Set V) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧ ∀ x ∈ K, -x ∈ K

/-- The density of the uniform law on `K`. -/
noncomputable def uniformDensity {α : Type*} [MeasureSpace α] (K : Set α) : α → ℝ :=
  K.indicator fun _ => (volume K).toReal⁻¹

/-- The deficit bound (1.3) holds with constant `c` for the uniform law on every centrally
symmetric convex body in `ℝⁿ`. -/
def IsDeficitConstUnif (q : ℝ) (n : ℕ) (c : ℝ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsSymmConvexBody K →
    IsDeficitConstFor q c (uniformDensity K)

/-- The best constant `C_{q,n}^unif` in the deficit bound for uniform laws on centrally symmetric
convex bodies in `ℝⁿ`, for `q > 0` and `n ≥ 2`. (In this range the set of admissible constants is
nonempty and bounded above and `C_{q,n}^unif` is its maximum, `isGreatest_bestConstUnif`. For
`n = 0` every constant is admissible and the value is the default `0` of `sSup`; no statement is
made outside `q > 0`, `n ≥ 2`.) -/
noncomputable def bestConstUnif (q : ℝ) (n : ℕ) : ℝ := sSup {c | IsDeficitConstUnif q n c}

end BNT
