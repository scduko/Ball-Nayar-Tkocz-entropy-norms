/-
# Proposition 4.1: comparing parallel sections

For a nice even log-concave planar density `G` (`IsNiceDensity`) and `r > 0`,
`B(r) - 2 b d(r) + L'(r) b² ≥ 0` for every `b ∈ ℝ` (`BNT.local_bound`).

Following the paper, put `γ = (m(r) - b)/r` and `S_γ(z) = ∫ (y - γ z)² G(z,y) dy`
(`BNT.shearMoment`), and `Q_r(b) = 2 b² - r S_γ'(r) / p(r)`. Then
* (4.3) `Q_r(b) = r (B - 2 b d + a b²)`                         (`shear_quadratic`),
* moving an interval across the origin gives `Q_r(b) ≥ 2(1 - e^{-L}) b²`
  (`moving_interval` and `amgm_drop`),
* comparison with the central section gives `Q_r(b) ≥ x b² + (x - 3/2) v`
  where `x = log (p(0)/p(r))` and `v = M(r)/p(r)` (`tangent_comparison`),
* and these combine (`combine_real`) since `0 ≤ L ≤ x` (`avgDrop_le_drop`).
-/
import BNT.MovingInterval
import BNT.TangentComparison

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- An elementary inequality: `L ≤ 2 (1 - e^{-L})` for `0 ≤ L ≤ 3/2`. -/
lemma le_two_mul_one_sub_exp_neg {L : ℝ} (h0 : 0 ≤ L) (h1 : L ≤ 3 / 2) :
    L ≤ 2 * (1 - Real.exp (-L)) := by
  set lam := L / (3 / 2) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := by rw [hlam, div_le_one (by norm_num)]; exact h1
  -- convexity of exp between 0 and -3/2
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-(3 / 2) : ℝ))
    (show 0 ≤ 1 - lam by linarith) hlam0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hL : lam * -(3 / 2) = -L := by rw [hlam]; field_simp
  rw [hL] at hconv
  -- e^{3/2} ≥ 4
  have hlog : Real.log 4 < 3 / 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_lt_d9]
  have h4 : Real.exp (-(3 / 2)) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (3 / 2) := Real.exp_le_exp.mpr hlog.le
  have : L = 3 / 2 * lam := by rw [hlam]; field_simp
  nlinarith

/-- Combination of the two estimates (4.5) (proof of Proposition 4.1). -/
lemma combine_real {Q L x v b : ℝ} (hL0 : 0 ≤ L) (hLx : L ≤ x) (hv : 0 ≤ v)
    (h1 : 2 * (1 - Real.exp (-L)) * b ^ 2 ≤ Q) (h2 : x * b ^ 2 + (x - 3 / 2) * v ≤ Q) :
    L * b ^ 2 ≤ Q := by
  rcases le_or_gt x (3 / 2) with hx | hx
  · have := le_two_mul_one_sub_exp_neg hL0 (hLx.trans hx)
    nlinarith [sq_nonneg b]
  · nlinarith [sq_nonneg b]

/-- **Proposition 4.1**, in the form used by the main argument: for a nice even log-concave
density, `B - 2 b d + L' b² ≥ 0` at every radius `r > 0` and every `b`. This is (4.2) without
the remainder and without dividing by `L'`. The remainder is kept in `local_bound_remainder`, and
the divided form (4.2) as printed is `local_bound_div` and `IsRegular.local_bound_div`. -/
theorem local_bound {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G) {r : ℝ} (hr : 0 < r) (b : ℝ) :
    0 ≤ localForm (secMoment G 0) (secMoment G 1) (secMoment G 2) r b := by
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
  have hc := combine_real hL.1 hL.2 hv h1 h2
  have hsq := hG.shear_quadratic hr b
  rw [← hQ] at hsq
  rw [hsq] at hc
  -- r (B - 2bd + a b²) ≥ L b²  ⟹  localForm ≥ 0
  unfold localForm
  have : 0 ≤ r * (momSlope p P₁ P₂ r - 2 * b * (deriv (condMean p P₁) r - condMean p P₁ r / r) +
      (logSlope p r - L / r) * b ^ 2) := by
    have e : r * (momSlope p P₁ P₂ r - 2 * b * (deriv (condMean p P₁) r - condMean p P₁ r / r) +
        (logSlope p r - L / r) * b ^ 2) =
        r * (momSlope p P₁ P₂ r - 2 * b * (deriv (condMean p P₁) r - condMean p P₁ r / r) +
          logSlope p r * b ^ 2) - L * b ^ 2 := by
      field_simp
      ring
    rw [e]; linarith
  exact (mul_nonneg_iff_of_pos_left hr).mp this

end BNT
