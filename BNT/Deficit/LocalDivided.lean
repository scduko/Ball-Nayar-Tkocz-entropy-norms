/-
# Proposition 4.1 in the divided form (4.2)

`local_bound_remainder` states Proposition 4.1 as `(x - 3/2)₊ v / r ≤ B - 2 b d + L' b²` for every
shift `b`, which also covers `L' = 0`. Here we record the form printed in the paper,

  `B ≥ d² / L' + (x - 3/2)₊ v / r`,

valid where `L' > 0`, by taking `b = d / L'`. We also record that `L' = a - L / r` is the
derivative of the average drop `L` and that `L' ≥ a / 2`, so `L' > 0` wherever the log-slope
`a = -p'/p` is positive.

The statements here are for the class `IsNiceDensity`, in which `a` may vanish on an interval, so
positivity of `L'` is a hypothesis. For a regularized pair `a(r) > 0` for every `r > 0`
(`IsRegular.logSlope_pos` in `BNT/Deficit/LogSlopePos.lean`), and (4.2) holds at every radius
(`IsRegular.local_bound_div`).
-/
import BNT.Deficit.LocalRemainder
import BNT.Sharp.SmallDrop.Normalized

open MeasureTheory Real Set Filter Topology

namespace BNT

variable {G : ℝ × ℝ → ℝ}

namespace IsNiceDensity

lemma continuous_logSlope_secMoment_zero (hG : IsNiceDensity G) :
    Continuous (logSlope (secMoment G 0)) :=
  (hG.continuous_deriv_secMoment' 0).neg.div (hG.differentiable_secMoment' 0).continuous
    fun s => (hG.secMoment_zero_pos s).ne'

/-- `L' = a - L / r` is the derivative of the average drop `L` at every `r > 0`. -/
theorem hasDerivAt_avgDrop (hG : IsNiceDensity G) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (avgDrop (logSlope (secMoment G 0)))
      (logSlope (secMoment G 0) r - avgDrop (logSlope (secMoment G 0)) r / r) r :=
  avgDrop_hasDerivAt hG.continuous_logSlope_secMoment_zero.continuousOn hr

/-- `L' ≥ a / 2 ≥ 0` at every `r > 0`. -/
theorem half_logSlope_le_avgDrop_deriv (hG : IsNiceDensity G) {r : ℝ} (hr : 0 < r) :
    logSlope (secMoment G 0) r / 2 ≤
      logSlope (secMoment G 0) r - avgDrop (logSlope (secMoment G 0)) r / r :=
  avgDrop_deriv_ge hG.continuous_logSlope_secMoment_zero.continuousOn
    (fun _ hs => hG.logSlope_secMoment_zero_nonneg hs)
    ((SmallDrop.logSlope_secMoment_zero_monotone hG).monotoneOn _) hr

end IsNiceDensity

/-- **Proposition 4.1**, equation (4.2): `B ≥ d² / L' + (x - 3/2)₊ v / r` at every radius `r > 0`
with `L'(r) > 0`. Here `d = m' - m / r`, `L' = a - L / r`, `x = log (p(0)/p(r))` and
`v = M(r)/p(r)`. -/
theorem local_bound_div (hG : IsNiceDensity G) {r : ℝ} (hr : 0 < r)
    (hL : 0 < logSlope (secMoment G 0) r - avgDrop (logSlope (secMoment G 0)) r / r) :
    (deriv (condMean (secMoment G 0) (secMoment G 1)) r -
          condMean (secMoment G 0) (secMoment G 1) r / r) ^ 2 /
        (logSlope (secMoment G 0) r - avgDrop (logSlope (secMoment G 0)) r / r) +
      localRemainder (secMoment G 0) (secMoment G 1) (secMoment G 2) r ≤
      momSlope (secMoment G 0) (secMoment G 1) (secMoment G 2) r := by
  set d := deriv (condMean (secMoment G 0) (secMoment G 1)) r -
    condMean (secMoment G 0) (secMoment G 1) r / r with hd
  set L' := logSlope (secMoment G 0) r - avgDrop (logSlope (secMoment G 0)) r / r with hL'
  have h := local_bound_remainder hG hr (d / L')
  unfold localForm at h
  rw [← hd, ← hL'] at h
  have e : momSlope (secMoment G 0) (secMoment G 1) (secMoment G 2) r - 2 * (d / L') * d +
      L' * (d / L') ^ 2 = momSlope (secMoment G 0) (secMoment G 1) (secMoment G 2) r -
        d ^ 2 / L' := by
    field_simp
    ring
  linarith

/-- Equation (4.2) at every radius where the log-slope `a = -p'/p` is positive. -/
theorem local_bound_div_of_logSlope_pos (hG : IsNiceDensity G) {r : ℝ} (hr : 0 < r)
    (ha : 0 < logSlope (secMoment G 0) r) :
    (deriv (condMean (secMoment G 0) (secMoment G 1)) r -
          condMean (secMoment G 0) (secMoment G 1) r / r) ^ 2 /
        (logSlope (secMoment G 0) r - avgDrop (logSlope (secMoment G 0)) r / r) +
      localRemainder (secMoment G 0) (secMoment G 1) (secMoment G 2) r ≤
      momSlope (secMoment G 0) (secMoment G 1) (secMoment G 2) r :=
  local_bound_div hG hr (by linarith [hG.half_logSlope_le_avgDrop_deriv hr])

end BNT
