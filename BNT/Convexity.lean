/-
# Convexity of `t ↦ N_q(Z + t Y)`

This is the heart of the paper: for an even log-concave planar density, the Rényi entropy
exponential of `Z + t Y` is a convex function of `t`.
-/
import BNT.Approximation

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- **Main convexity theorem** (Theorem 1.1, norm assertion, for finite `q > 0`). -/
theorem convexOn_entropyPow_lineDensity {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F)
    {q : ℝ} (hq : 0 < q) : ConvexOn ℝ univ (fun t => entropyPow q (lineDensity F t)) :=
  ConvexOn.of_tendsto ((eventually_isRegular_regSeq hF).mono fun _ hj =>
      hj.convexOn_entropyPow hq)
    (tendsto_entropyPow_regSeq hF hq)

end BNT
