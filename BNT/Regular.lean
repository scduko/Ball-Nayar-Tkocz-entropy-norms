/-
# Regularized pairs

A pair is *regularized* if it is the sum of a compactly supported even log-concave pair and an
independent isotropic Gaussian (`BNT.RegularDefs`). All quantitative facts used in the
second-variation argument are proved in:
* `BNT.RegularBasic`: `IsRegular.isEvenLogConcaveDensity` and `IsRegular.isNiceDensity_shear`
  (every shear `(Z + tY, Y)` is a nice density in the sense of `IsNiceDensity`, the
  regularity under which Section 4 is formalized);
* `BNT.RegularMoments`: `IsRegular.goodFamily` (the line densities `t ↦ p_t` can be
  differentiated twice under the integral sign, with `∂_t p_t = -∂_z P₁` and
  `∂_t² p_t = ∂_z² P₂`) and `IsRegular.sectionData` (the bounds needed for integration by parts).
-/
import BNT.RegularBasic
import BNT.RegularMoments
import BNT.LocalBound
