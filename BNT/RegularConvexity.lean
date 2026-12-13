/-
# Convexity along lines for regularized pairs (Section 5, first part)

For a regularized pair, `t ↦ N_q(Z + tY)` is convex. If `p` is the density of `Z + tY`
and `I = ∫ p^q`, its second derivative is `(N_q / I²) · q · varGap` for the sheared pair
`(Z + tY, Y)` (Lemma 2.1). At `q = 1` we have `I = 1`. The factor `N_q / I²` is positive.
Lemma 3.1 and Proposition 4.1 give nonnegativity of `varGap` by (5.1).
-/
import BNT.Regular
import BNT.VariationIdentity
import BNT.VarGap
import BNT.Marginal

open MeasureTheory Real Set Filter Topology

namespace BNT

theorem IsRegular.convexOn_entropyPow {F : ℝ × ℝ → ℝ} (hF : IsRegular F) {q : ℝ} (hq : 0 < q) :
    ConvexOn ℝ univ (fun t => entropyPow q (lineDensity F t)) := by
  refine hF.goodFamily.convexOn_entropyPow hq fun t => ?_
  have hN := hF.isNiceDensity_shear t
  have hS := hF.sectionData t
  have e : lineDensity F t = secMoment (shear t F) 0 := funext fun z => (secMoment_shear F t z).symm
  have h1 : ∫ z, secMoment (shear t F) 0 z = 1 := by
    rw [← e]; exact hF.isEvenLogConcaveDensity.integral_lineDensity t
  rw [e, secondVar1_eq hq hS h1]
  exact mul_nonneg hq.le (varGap_nonneg hq hS hN.isLogConcave_secMoment_zero
    hN.secMoment_zero_even hN.secMoment_one_odd hN.secMoment_two_even
    fun r hr b => local_bound hN hr b)

end BNT
