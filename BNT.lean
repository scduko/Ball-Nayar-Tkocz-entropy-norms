/-
# The Ball–Nayar–Tkocz conjecture on entropy norms

Root module of the formalization of S. D. Kominers, "The Ball–Nayar–Tkocz conjecture on entropy
norms" (Hexagon 2612.01485v1). Importing `BNT` gives every result. The main statements:

* Theorem 1.1 (planar form): `BNT.bnt_conjecture`, `BNT.renyi_triangle`, `BNT.entropyPow_deficit`,
  `BNT.infinity_triangle`, `BNT.convexOn_entropyPow_lineDensity` (`Main`, `Deficit`, `Infinity`).
* Theorem 1.1 (in `ℝⁿ`): `BNT.IsEvenLogConcaveDensityOn.entropyNorm_add_le`, `entropyNorm_deficit`,
  `entropyNorm_add_eq_iff`, `strictConvex_entropyNorm_ball`, `entropyNormTop_add_le`
  (`HigherDim`), and the same for a law symmetric about any point (`HigherDim.Center`).
* Theorems 1.2 and 8.1: `BNT.optimal_order`, `BNT.bestConstUnif_two`, `BNT.isGreatest_square`
  (`OptimalOrder`).
* Theorem 1.3 and (1.4): `BNT.strictConvex_crossSectionBody`, `BNT.crossSectionRadius_eq`
  (`CrossSection`).
* Section 9: `BNT.Triangle.not_lineConvex`, `BNT.Exponential.not_convexOn_entropyPow`,
  `BNT.GaussianExample.not_convexOn_entropy` (`Examples`).

The remaining imports are leaf modules holding supporting statements in the form printed in the
paper. See `README.md` and `docs/paper-to-lean.md` for the correspondence with the paper.
-/
import BNT.Main
import BNT.Deficit
import BNT.Infinity
import BNT.HigherDim
import BNT.OptimalOrder
import BNT.CrossSection
import BNT.Examples.Triangle
import BNT.Examples.Exponential
import BNT.Examples.Gaussian
import BNT.HigherDim.Center
import BNT.BestConst.Ratios
import BNT.Deficit.LocalDivided
import BNT.Deficit.NormalizedBounds
import BNT.SecondVariation
import BNT.BestConst.Regularized
import BNT.WeightedVariance.Equality
import BNT.Deficit.LogSlopePos
import BNT.Square.PaperForm
import BNT.BestConst.Translate
import BNT.CrossSection.General
import BNT.Examples.PaperForm
