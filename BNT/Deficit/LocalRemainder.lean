/-
# Proposition 4.1 with its remainder

`B - 2 b d + L' b² ≥ (x - 3/2)₊ v / r`, where `x = log (p(0)/p(r))` and `v = M(r)/p(r)`.
-/
import BNT.LocalBound

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- The remainder in Proposition 4.1: `(x - 3/2)₊ v / r`. -/
noncomputable def localRemainder (p P₁ P₂ : ℝ → ℝ) (r : ℝ) : ℝ :=
  max (Real.log (p 0 / p r) - 3 / 2) 0 * (centMoment p P₁ P₂ r / p r) / r

lemma localRemainder_nonneg {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G) {r : ℝ} (hr : 0 < r) :
    0 ≤ localRemainder (secMoment G 0) (secMoment G 1) (secMoment G 2) r := by
  unfold localRemainder
  have hp := hG.secMoment_zero_pos r
  have hM := hG.centMoment_nonneg r
  have hmax : 0 ≤ max (Real.log (secMoment G 0 0 / secMoment G 0 r) - 3 / 2) 0 := le_max_right _ _
  positivity

lemma continuousOn_localRemainder {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G) :
    ContinuousOn (localRemainder (secMoment G 0) (secMoment G 1) (secMoment G 2)) (Ioi 0) := by
  have hp : Continuous (secMoment G 0) := (hG.differentiable_secMoment (by norm_num)).continuous
  have hP₁ : Continuous (secMoment G 1) := (hG.differentiable_secMoment (by norm_num)).continuous
  have hP₂ : Continuous (secMoment G 2) := (hG.differentiable_secMoment (by norm_num)).continuous
  have hpos := hG.secMoment_zero_pos
  have hM : Continuous (centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2)) := by
    unfold centMoment
    exact hP₂.sub ((hP₁.pow 2).div hp fun z => (hpos z).ne')
  have hx : Continuous fun r => Real.log (secMoment G 0 0 / secMoment G 0 r) :=
    (continuous_const.div hp fun z => (hpos z).ne').log fun z =>
      (div_pos (hpos 0) (hpos z)).ne'
  unfold localRemainder
  refine ContinuousOn.div (Continuous.continuousOn ?_) continuousOn_id fun r hr => ?_
  · exact ((hx.sub continuous_const).max continuous_const).mul
      (hM.div hp fun z => (hpos z).ne')
  · exact (mem_Ioi.mp hr).ne'

/-- **Proposition 4.1** (with remainder). -/
theorem local_bound_remainder {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G) {r : ℝ} (hr : 0 < r)
    (b : ℝ) :
    localRemainder (secMoment G 0) (secMoment G 1) (secMoment G 2) r ≤
      localForm (secMoment G 0) (secMoment G 1) (secMoment G 2) r b := by
  set p := secMoment G 0
  set P₁ := secMoment G 1
  set P₂ := secMoment G 2
  set γ := (condMean p P₁ r - b) / r with hγ
  have hb : condMean p P₁ r - γ * r = b := by rw [hγ]; field_simp; ring
  have hp : 0 < p r := hG.secMoment_zero_pos r
  set L := avgDrop (logSlope p) r
  set x := Real.log (p 0 / p r)
  set v := centMoment p P₁ P₂ r / p r
  set Q := 2 * b ^ 2 - r * deriv (shearMoment G γ) r / p r with hQ
  have hμ := hG.amgm_drop hr
  set μ := ∫ s in (0 : ℝ)..r, p s
  have hμpos : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  -- first estimate: Q ≥ 2 (1 - e^{-L}) b²
  have h1 : 2 * (1 - Real.exp (-L)) * b ^ 2 ≤ Q := by
    have hmi := hG.moving_interval hr γ
    rw [hb] at hmi
    have hmi' : deriv (shearMoment G γ) r * μ ≤ 2 * p r ^ 2 * b ^ 2 := (le_div_iff₀ hμpos).mp hmi
    have hrS : r * deriv (shearMoment G γ) r / p r ≤ 2 * r * p r * b ^ 2 / μ := by
      rw [div_le_div_iff₀ hp hμpos]
      have := mul_le_mul_of_nonneg_left hmi' hr.le
      nlinarith
    have hexp : r * p r / μ ≤ Real.exp (-L) := by
      rw [div_le_iff₀ hμpos, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
      exact hμ
    have : 2 * r * p r * b ^ 2 / μ = 2 * b ^ 2 * (r * p r / μ) := by ring
    rw [this] at hrS
    nlinarith [sq_nonneg b]
  -- second estimate: Q ≥ x b² + (x - 3/2) v
  have h2 : x * b ^ 2 + (x - 3 / 2) * v ≤ Q := by
    have htc := hG.tangent_comparison hr γ
    rw [hb] at htc
    rw [hQ]
    have : -r * deriv (shearMoment G γ) r / p r = -(r * deriv (shearMoment G γ) r / p r) := by
      ring
    rw [this] at htc
    nlinarith
  have hL := hG.avgDrop_le_drop hr
  have hv : 0 ≤ v := div_nonneg (hG.centMoment_nonneg r) hp.le
  -- the remainder estimate: `(x - 3/2)₊ v ≤ Q - L b²`
  have hc : max (x - 3 / 2) 0 * v ≤ Q - L * b ^ 2 := by
    rcases le_or_gt x (3 / 2) with hx | hx
    · rw [max_eq_right (by linarith)]
      have := combine_real hL.1 hL.2 hv h1 h2
      linarith
    · rw [max_eq_left (by linarith)]
      nlinarith [sq_nonneg b, hL.2]
  have hsq := hG.shear_quadratic hr b
  rw [← hQ] at hsq
  rw [hsq] at hc
  unfold localForm localRemainder
  rw [div_le_iff₀ hr]
  have e : (momSlope p P₁ P₂ r - 2 * b * (deriv (condMean p P₁) r - condMean p P₁ r / r) +
      (logSlope p r - L / r) * b ^ 2) * r =
      r * (momSlope p P₁ P₂ r - 2 * b * (deriv (condMean p P₁) r - condMean p P₁ r / r) +
        logSlope p r * b ^ 2) - L * b ^ 2 := by
    field_simp
    ring
  rw [e]
  exact hc

end BNT
