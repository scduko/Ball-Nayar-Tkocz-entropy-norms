/-
# Regularized pairs: basic properties

The density of a regularized pair is an even log-concave probability density (Prékopa), and every
shear of it is a nice density in the sense of `IsNiceDensity` (the regularity under which
Section 4 is formalized): positive, continuous, with Gaussian decay and a continuous partial
derivative in the first variable with Gaussian decay.
-/
import BNT.RegularDefs
import BNT.NiceDensity
import BNT.Marginal
import BNT.RegularBasic.LogConcave
import BNT.RegularBasic.Analytic

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace IsRegular

variable {F : ℝ × ℝ → ℝ} (hF : IsRegular F)
include hF

theorem isEvenLogConcaveDensity : IsEvenLogConcaveDensity F := by
  obtain ⟨f₀, R, σ, hσ, hs, rfl⟩ := hF
  exact ⟨hs.isLogConcave_gaussReg hσ, hs.integrable_gaussReg hσ, hs.integral_gaussReg hσ,
    hs.gaussReg_neg⟩

theorem isNiceDensity_shear (t : ℝ) : IsNiceDensity (shear t F) := by
  have hE := (isEvenLogConcaveDensity hF).shear' t
  obtain ⟨f₀, R, σ, hσ, hs, rfl⟩ := hF
  obtain ⟨C, c, hC, hc, hdec⟩ := hs.decay_gaussReg hσ
  obtain ⟨C₁, c₁, hC₁, hc₁, hdec₁⟩ := hs.decay_gaussRegD hσ
  have ht : 0 < 2 + 2 * t ^ 2 := by positivity
  refine ⟨fun x => hs.gaussReg_pos hσ _, hE.even, hE.logConcave,
    (hs.continuous_gaussReg hσ).comp (by fun_prop),
    ⟨C, c / (2 + 2 * t ^ 2), div_pos hc ht,
      fun x => (le_abs_self _).trans (decay_shear hC hc hdec t x)⟩,
    ⟨fun x => gaussRegD σ f₀ (x.1 - t * x.2, x.2), (hs.continuous_gaussRegD hσ).comp (by fun_prop),
      fun z y => ?_, C₁, c₁ / (2 + 2 * t ^ 2), div_pos hc₁ ht,
      fun x => decay_shear hC₁ hc₁ hdec₁ t x⟩⟩
  exact (hs.hasDerivAt_gaussReg hσ (z - t * y) y).comp_sub_const z (t * y)

end IsRegular

end BNT
