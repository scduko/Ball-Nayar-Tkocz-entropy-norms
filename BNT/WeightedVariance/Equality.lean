/-
# Lemma 3.1 in the paper's form: the remainder identity (3.5) and the equality case

Let `p` be a smooth, positive, even log-concave probability density on `ℝ` such that
`a = -p'/p` is positive on `(0, ∞)` and has at most polynomial growth, and let `m` be smooth and
odd with `m`, `m'` of at most polynomial growth. With `w = p^q / ∫ p^q`, `k(r) = m(r)/r`,
`d = m' - k`, `L(r) = (1/r) ∫₀ʳ s a(s) ds` and `L' = a - L/r`, Lemma 3.1 states

`Var_w(m') ≤ 2 ∫₀^∞ w (a / L') d² dr`,                                              (3.2)

with equality exactly when `m(r) = r (α + β L(r))` for `r > 0`. The proof gives the identity

`2 ∫₀^∞ w (a/L') d² dr - Var_w(m') = (E_ν k - k_*)² + ∫₀^∞ (T_q/L') L_q² (ψ')² dr`,     (3.5)

where `dν = -2 r w'(r) dr` is the mixing law, `L_q = L - 1/q`, `r_q` is the zero of `L_q`,
`k_* = k(r_q)`, `ψ = (k - k_*)/L_q` and `T_q = 2 r w L`.

The inequality in the form used for the main theorems is `BNT.weighted_variance_core`; it is
proved there under weaker hypotheses and by a different argument. This file proves the
statement of the lemma as it is in the paper.

The definitions (`Hyp`, `weight`, `varW`, `secant`, `dev`, `dropDeriv`, `bound`, `mixMean`, `psi`,
`remainder`) are in `Equality/Defs.lean`. The proof follows the paper: `Equality/Basic.lean`
collects the consequences of the hypotheses (the relations (3.1), exponential decay of `w`,
polynomial growth), `Equality/Parts.lean` proves the law of total variance (3.3),
`Equality/Remainder.lean` the tail identity (3.4) and the integration by parts leading to (3.5),
and `Equality/EqualityCase.lean` the equality case. `Equality/Witness.lean` checks that the
hypotheses are satisfied by the standard Gaussian density and `m(z) = z`.
-/
import BNT.WeightedVariance.Equality.EqualityCase
import BNT.WeightedVariance.Equality.Witness

open MeasureTheory Real Set
open scoped ContDiff

namespace BNT

namespace Lemma31

variable {p m : ℝ → ℝ} {q : ℝ}

/-- `L - 1/q` has a unique zero `r_q` on `(0, ∞)`. -/
theorem existsUnique_avgDrop_eq (hq : 0 < q) (h : Hyp p m) :
    ∃! rq : ℝ, 0 < rq ∧ avgDrop (logSlope p) rq = 1 / q := by
  obtain ⟨rq, hrq, hL⟩ := exists_avgDrop_eq h.a_contOn (fun _ hr => h.a_nonneg hr) h.a_monoOn
    ⟨1, one_pos, h.a_pos 1 one_pos⟩ (one_div_pos.2 hq)
  refine ⟨rq, ⟨hrq, hL⟩, fun r hr => ?_⟩
  exact h.L_strictMonoOn.injOn (mem_Ici.2 hr.1.le) (mem_Ici.2 hrq.le) (hr.2.trans hL.symm)

/-- **The remainder identity (3.5).** -/
theorem variance_remainder (hq : 0 < q) (h : Hyp p m) {rq : ℝ} (hrq : 0 < rq)
    (hL : avgDrop (logSlope p) rq = 1 / q) :
    bound q p m - varW q p m = (mixMean q p m - secant m rq) ^ 2 + remainder q p m rq := by
  obtain ⟨-, hrem⟩ := h.remainder_eq hrq hL hq (m := m)
  rw [h.bound_eq hq, h.varW_eq hq (secant m rq), hrem]
  ring

/-- **Lemma 3.1**, inequality (3.2). -/
theorem weighted_variance (hq : 0 < q) (h : Hyp p m) : varW q p m ≤ bound q p m := by
  obtain ⟨rq, ⟨hrq, hL⟩, -⟩ := existsUnique_avgDrop_eq hq h
  have hid := variance_remainder hq h hrq hL
  have hrem := h.remainder_nonneg hq (rq := rq)
  nlinarith [sq_nonneg (mixMean q p m - secant m rq)]

/-- **Lemma 3.1**, the equality case: equality holds in (3.2) exactly when
`m(r) = r (α + β L(r))` for `r > 0`, with real constants `α`, `β`. -/
theorem weighted_variance_eq_iff (hq : 0 < q) (h : Hyp p m) :
    varW q p m = bound q p m ↔
      ∃ α β : ℝ, ∀ r, 0 < r → m r = r * (α + β * avgDrop (logSlope p) r) := by
  obtain ⟨rq, ⟨hrq, hL⟩, -⟩ := existsUnique_avgDrop_eq hq h
  have hid := variance_remainder hq h hrq hL
  have hrem := h.remainder_nonneg hq (rq := rq)
  constructor
  · intro heq
    have h0 : remainder q p m rq = 0 := by
      nlinarith [sq_nonneg (mixMean q p m - secant m rq)]
    refine ⟨secant m rq - dev m rq / rq / dropDeriv p rq / q, dev m rq / rq / dropDeriv p rq,
      fun r hr => ?_⟩
    have hk := h.secant_eq_of_remainder_eq_zero hrq hL hq h0 hr
    have hmr : m r = r * secant m r := by
      unfold secant
      field_simp
    rw [hmr, hk]
    ring
  · rintro ⟨α, β, hm⟩
    have h1 := h.remainder_of_affine hm hrq hL (q := q)
    have h2 := h.mixMean_of_affine hm hq
    have h3 := Hyp.secant_of_affine hm hrq
    rw [hL] at h3
    rw [h1, h2, h3] at hid
    have e : α + β / q - (α + β * (1 / q)) = 0 := by ring
    rw [e] at hid
    linarith

/-! ### Integrability

Under the hypotheses of Lemma 3.1 all the integrals entering `varW`, `bound`, `mixMean` and
`remainder` are integrals of integrable functions, so that the statements above are not affected
by the convention that the integral of a non-integrable function is zero. -/

theorem integrable_weight_mul_deriv_sq (hq : 0 < q) (h : Hyp p m) :
    Integrable (fun z => weight q p z * deriv m z ^ 2) :=
  h.integrable_w_mul hq ((show PolyBd (deriv m) from h.m'_growth).pow 2)
    (h.dm_cont.measurable.pow_const 2)

theorem integrable_weight_mul_deriv (hq : 0 < q) (h : Hyp p m) :
    Integrable (fun z => weight q p z * deriv m z) :=
  h.integrable_w_mul hq h.m'_growth h.dm_cont.measurable

theorem integrableOn_bound (hq : 0 < q) (h : Hyp p m) :
    IntegrableOn (fun r => weight q p r * (logSlope p r / dropDeriv p r) * dev m r ^ 2)
      (Ioi 0) :=
  h.integrableOn_of_eq hq (h.pg_ratio.mul (h.pg_dev.pow 2))
    ((h.a_cont.measurable.div h.measurable_dropDeriv).mul (h.measurable_dev.pow_const 2))
    fun r _ => by ring

theorem integrableOn_mixMean (hq : 0 < q) (h : Hyp p m) :
    IntegrableOn (fun r => secant m r * (-2 * r * deriv (weight q p) r)) (Ioi 0) :=
  h.integrableOn_of_eq hq ((((PG.const (2 * q)).mul PG.id).mul h.pg_a).mul h.pg_secant)
    (((measurable_const.mul measurable_id).mul h.a_cont.measurable).mul h.measurable_secant)
    fun r _ => by rw [h.w_deriv]; ring

theorem integrableOn_remainder (hq : 0 < q) (h : Hyp p m) {rq : ℝ} (hrq : 0 < rq)
    (hL : avgDrop (logSlope p) rq = 1 / q) :
    IntegrableOn (fun r => 2 * r * weight q p r * avgDrop (logSlope p) r / dropDeriv p r *
      (avgDrop (logSlope p) r - 1 / q) ^ 2 * deriv (psi q p m rq) r ^ 2) (Ioi 0) :=
  (h.remainder_eq hrq hL hq).1

end Lemma31

end BNT
