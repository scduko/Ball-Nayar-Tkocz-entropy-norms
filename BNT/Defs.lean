/-
# Basic definitions for the Ball–Nayar–Tkocz entropy-norm conjecture

We work with probability densities on `ℝ` and `ℝ × ℝ`.

* `BNT.IsLogConcave f` : multiplicative log-concavity, `f x ^ (1-θ) * f y ^ θ ≤ f ((1-θ)•x + θ•y)`.
* `BNT.entropyPow q p` : the Rényi entropy exponential `N_q(p) = exp h_q(p)` of a density `p` on
  `ℝ`, where `q = 1` is the Shannon case `exp (-∫ p log p)`.
* `BNT.lineDensity F t` : the density of `Z + t Y` when `(Z, Y)` has density `F` on `ℝ²`.
* `BNT.IsEvenLogConcaveDensity F` : `F` is a centrally symmetric log-concave probability density.
-/
import Mathlib

open MeasureTheory Real

namespace BNT

/-- A nonnegative function is log-concave if `f x ^ (1-θ) * f y ^ θ ≤ f ((1-θ)•x + θ•y)`
for all `x y` and `θ ∈ [0,1]` (this is the usual definition with `log 0 = -∞`). -/
def IsLogConcave {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x y : E, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    f x ^ (1 - θ) * f y ^ θ ≤ f ((1 - θ) • x + θ • y)

/-- The Rényi entropy exponential `N_q(p) = exp (h_q p)` of a probability density `p` on `ℝ`.
For `q ≠ 1` this is `(∫ p^q)^(1/(1-q))`; for `q = 1` it is the Shannon entropy exponential
`exp (∫ -p log p)`. (This is the paper's `N_q`. It is not the quantity `exp (2 h) / (2 π e)`
usually called the entropy power; the Lean name `entropyPow` is kept for brevity.) -/
noncomputable def entropyPow (q : ℝ) (p : ℝ → ℝ) : ℝ :=
  if q = 1 then Real.exp (∫ z, Real.negMulLog (p z)) else (∫ z, p z ^ q) ^ (1 - q)⁻¹

/-- If `(Z, Y)` has density `F` on `ℝ²`, then `Z + t Y` has density `lineDensity F t`. -/
noncomputable def lineDensity (F : ℝ × ℝ → ℝ) (t z : ℝ) : ℝ := ∫ y, F (z - t * y, y)

/-- A centrally symmetric (even) log-concave probability density on `ℝ²`. -/
structure IsEvenLogConcaveDensity (F : ℝ × ℝ → ℝ) : Prop where
  logConcave : IsLogConcave F
  integrable : Integrable F
  integral_eq_one : ∫ x, F x = 1
  even : ∀ x, F (-x) = F x

/-- The horizontal shear of a planar density: if `(Z, Y)` has density `F`, then
`(Z + t Y, Y)` has density `shear t F`. -/
def shear (t : ℝ) (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun x => F (x.1 - t * x.2, x.2)

lemma lineDensity_shear (F : ℝ × ℝ → ℝ) (s t : ℝ) :
    lineDensity (shear s F) t = lineDensity F (s + t) := by
  funext z
  simp only [lineDensity, shear]
  congr 1
  funext y
  congr 1
  ext <;> simp
  ring

lemma shear_shear (F : ℝ × ℝ → ℝ) (s t : ℝ) : shear t (shear s F) = shear (s + t) F := by
  funext x
  simp only [shear]
  congr 1
  ext <;> simp
  ring

lemma lineDensity_zero (F : ℝ × ℝ → ℝ) (z : ℝ) : lineDensity F 0 z = ∫ y, F (z, y) := by
  simp [lineDensity]

end BNT
