/-
# Lemma 3.1 in the paper's form: definitions

The hypotheses and the quantities entering Lemma 3.1 of the paper, the inequality (3.2) and the
remainder identity (3.5). See `BNT/WeightedVariance/Equality.lean` for the statements.
-/
import BNT.Sections

open MeasureTheory Real Set
open scoped ContDiff

namespace BNT

namespace Lemma31

/-- At most polynomial growth. -/
def PolyGrowth (f : ℝ → ℝ) : Prop := ∃ (C : ℝ) (k : ℕ), ∀ z, |f z| ≤ C * (1 + |z|) ^ k

/-- The hypotheses of Lemma 3.1 on the density `p` and the function `m`. -/
structure Hyp (p m : ℝ → ℝ) : Prop where
  p_smooth : ContDiff ℝ ∞ p
  p_pos : ∀ z, 0 < p z
  p_even : ∀ z, p (-z) = p z
  p_logConcave : IsLogConcave p
  p_integrable : Integrable p
  p_integral : ∫ z, p z = 1
  a_pos : ∀ r, 0 < r → 0 < logSlope p r
  a_growth : PolyGrowth (logSlope p)
  m_smooth : ContDiff ℝ ∞ m
  m_odd : ∀ z, m (-z) = -m z
  m_growth : PolyGrowth m
  m'_growth : PolyGrowth (deriv m)

/-- The weight `w = p^q / ∫ p^q`. -/
noncomputable def weight (q : ℝ) (p : ℝ → ℝ) (z : ℝ) : ℝ := p z ^ q / ∫ x, p x ^ q

/-- `Var_w(m')`. -/
noncomputable def varW (q : ℝ) (p m : ℝ → ℝ) : ℝ :=
  (∫ z, weight q p z * deriv m z ^ 2) - (∫ z, weight q p z * deriv m z) ^ 2

/-- The secant slope `k(r) = m(r)/r`. -/
noncomputable def secant (m : ℝ → ℝ) (r : ℝ) : ℝ := m r / r

/-- `d = m' - k`. -/
noncomputable def dev (m : ℝ → ℝ) (r : ℝ) : ℝ := deriv m r - secant m r

/-- `L' = a - L/r`. -/
noncomputable def dropDeriv (p : ℝ → ℝ) (r : ℝ) : ℝ :=
  logSlope p r - avgDrop (logSlope p) r / r

/-- The right side of (3.2): `2 ∫₀^∞ w (a/L') d² dr`. -/
noncomputable def bound (q : ℝ) (p m : ℝ → ℝ) : ℝ :=
  2 * ∫ r in Ioi (0 : ℝ), weight q p r * (logSlope p r / dropDeriv p r) * dev m r ^ 2

/-- `E_ν k = ∫₀^∞ k dν` for the mixing law `dν = -2 r w'(r) dr`. -/
noncomputable def mixMean (q : ℝ) (p m : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), secant m r * (-2 * r * deriv (weight q p) r)

/-- `ψ = (k - k_*)/L_q` with `k_* = k(r_q)` and `L_q = L - 1/q`. -/
noncomputable def psi (q : ℝ) (p m : ℝ → ℝ) (rq r : ℝ) : ℝ :=
  (secant m r - secant m rq) / (avgDrop (logSlope p) r - 1 / q)

/-- The last term of (3.5): `∫₀^∞ (T_q/L') L_q² (ψ')² dr` with `T_q = 2 r w L`. -/
noncomputable def remainder (q : ℝ) (p m : ℝ → ℝ) (rq : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), 2 * r * weight q p r * avgDrop (logSlope p) r / dropDeriv p r *
    (avgDrop (logSlope p) r - 1 / q) ^ 2 * deriv (psi q p m rq) r ^ 2

end Lemma31

end BNT
