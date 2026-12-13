/-
# Regularized pairs: definitions

A pair is *regularized* if it is the sum of a compactly supported even log-concave pair and an
independent isotropic Gaussian. Its density is the Gaussian convolution `gaussReg σ f₀` of a
bounded, compactly supported, even log-concave probability density `f₀`.
-/
import BNT.Gaussian
import BNT.Defs

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- Convolution of `f₀` with the isotropic Gaussian of variance `σ²` in each coordinate. -/
noncomputable def gaussReg (σ : ℝ) (f₀ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ x', f₀ x' * (gauss1 σ (x.1 - x'.1) * gauss1 σ (x.2 - x'.2))

/-- A bounded even log-concave probability density supported in the box `[-R, R]²`. -/
structure IsSeed (f₀ : ℝ × ℝ → ℝ) (R : ℝ) : Prop where
  logConcave : IsLogConcave f₀
  even : ∀ x, f₀ (-x) = f₀ x
  integrable : Integrable f₀
  integral_eq_one : ∫ x, f₀ x = 1
  bdd : ∃ M, ∀ x, f₀ x ≤ M
  support : ∀ x, f₀ x ≠ 0 → |x.1| ≤ R ∧ |x.2| ≤ R

lemma IsSeed.nonneg {f₀ : ℝ × ℝ → ℝ} {R : ℝ} (hf₀ : IsSeed f₀ R) (x : ℝ × ℝ) : 0 ≤ f₀ x :=
  hf₀.logConcave.1 x

/-- The density of a regularized pair. -/
def IsRegular (F : ℝ × ℝ → ℝ) : Prop :=
  ∃ (f₀ : ℝ × ℝ → ℝ) (R σ : ℝ), 0 < σ ∧ IsSeed f₀ R ∧ F = gaussReg σ f₀

end BNT
