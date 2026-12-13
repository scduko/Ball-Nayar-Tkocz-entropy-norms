/-
# Lemma 3.1 in the paper's form: the total variance identity

Integrations by parts on `(0, ∞)` against the weight `w = p^q / ∫ p^q`, using `w' = -q a w`:

* the mixing law `dν = -2 r w' dr = 2 q r a w dr` has mass one (`integral_w_ra`);
* `E_ν k = E_w m'` (`mixMean_eq`);
* the law of total variance (3.3), in the form
  `∫₀^∞ w (m' - c)² = ∫₀^∞ w d² + ∫₀^∞ q r a w (k - c)²` for every constant `c`
  (`total_variance`).

The boundary terms vanish because `w` decays exponentially while all other factors grow at most
polynomially.
-/
import BNT.WeightedVariance.Equality.Basic

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace BNT

namespace Lemma31

/-- Integration by parts on `(0, ∞)` with vanishing boundary terms. -/
lemma integral_eq_of_hasDerivAt_sub {g A B : ℝ → ℝ} (hc : ContinuousWithinAt g (Ici 0) 0)
    (hg0 : g 0 = 0) (hd : ∀ r, 0 < r → HasDerivAt g (A r - B r) r)
    (hA : IntegrableOn A (Ioi 0)) (hB : IntegrableOn B (Ioi 0))
    (hlim : Tendsto g atTop (𝓝 0)) : ∫ r in Ioi 0, A r = ∫ r in Ioi 0, B r := by
  have := integral_Ioi_of_hasDerivAt_of_tendsto hc (fun x hx => hd x hx) (hA.sub hB) hlim
  rw [integral_sub hA hB, hg0, sub_zero] at this
  linarith

/-- Continuity from the right at `0` from a limit along `𝓝[>] 0`. -/
lemma continuousWithinAt_Ici_zero {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) : ContinuousWithinAt g (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  unfold ContinuousWithinAt
  rwa [hg0]

namespace Hyp

variable {p m : ℝ → ℝ} {q : ℝ} (h : Hyp p m) (hq : 0 < q)
include h hq

/-- Integrability on `(0, ∞)` of a function equal there to the weight times a measurable
function of polynomial growth. -/
lemma integrableOn_of_eq {f g : ℝ → ℝ} (hf : PG f) (hm : Measurable f)
    (hfg : ∀ r, 0 < r → g r = weight q p r * f r) : IntegrableOn g (Ioi 0) :=
  (h.integrableOn_w_mul hq hf hm).congr_fun (fun r hr => (hfg r hr).symm) measurableSet_Ioi

lemma integrableOn_w : IntegrableOn (weight q p) (Ioi 0) :=
  h.integrableOn_of_eq hq (PG.const 1) measurable_const fun r _ => by ring

lemma two_integral_w : 2 * ∫ r in Ioi 0, weight q p r = 1 := by
  rw [← integral_eq_two_mul_integral_Ioi_of_even (fun z => h.w_even (q := q) z), h.w_integral hq]

/-- The mixing law has mass one: `∫₀^∞ q r a w = ∫₀^∞ w`. -/
lemma integral_w_ra :
    ∫ r in Ioi 0, weight q p r * (q * r * logSlope p r) = ∫ r in Ioi 0, weight q p r := by
  symm
  refine integral_eq_of_hasDerivAt_sub (g := fun r => r * weight q p r) ?_ (by simp) ?_ ?_ ?_ ?_
  · exact (continuous_id.mul h.w_cont).continuousWithinAt
  · intro r _
    exact ((hasDerivAt_id' r).mul (h.w_hasDerivAt r)).congr_deriv (by ring)
  · exact h.integrableOn_w hq
  · exact h.integrableOn_w_mul hq (((PG.const q).mul PG.id).mul h.pg_a)
      ((measurable_const.mul measurable_id).mul h.a_cont.measurable)
  · exact (h.tendsto_w_mul hq PG.id).congr fun r => mul_comm _ _

lemma integrableOn_w_dm : IntegrableOn (fun r => weight q p r * deriv m r) (Ioi 0) :=
  h.integrableOn_w_mul hq h.pg_dm h.dm_cont.measurable

/-- `E_ν k = E_w m'`. -/
lemma mixMean_eq : mixMean q p m = 2 * ∫ r in Ioi 0, weight q p r * deriv m r := by
  have h1 : mixMean q p m = 2 * ∫ r in Ioi 0, weight q p r * (q * logSlope p r * m r) := by
    unfold mixMean
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : r ≠ 0 := ne_of_gt hr
    simp only [h.w_deriv, secant]
    field_simp
  rw [h1]
  congr 1
  symm
  refine integral_eq_of_hasDerivAt_sub (g := fun r => weight q p r * m r) ?_
    (by simp [h.m_zero]) ?_ ?_ ?_ ?_
  · exact (h.w_cont.mul h.m_cont).continuousWithinAt
  · intro r _
    exact ((h.w_hasDerivAt r).mul (h.m_hasDerivAt r)).congr_deriv (by ring)
  · exact h.integrableOn_w_dm hq
  · exact h.integrableOn_w_mul hq (((PG.const q).mul h.pg_a).mul h.pg_m)
      ((measurable_const.mul h.a_cont.measurable).mul h.m_cont.measurable)
  · exact h.tendsto_w_mul hq h.pg_m

lemma integrableOn_w_dev_sq : IntegrableOn (fun r => weight q p r * dev m r ^ 2) (Ioi 0) :=
  h.integrableOn_w_mul hq (h.pg_dev.pow 2) (h.measurable_dev.pow_const 2)

lemma integrableOn_nu_sq (c : ℝ) :
    IntegrableOn (fun r => weight q p r * (q * r * logSlope p r) * (secant m r - c) ^ 2)
      (Ioi 0) :=
  h.integrableOn_of_eq hq
    ((((PG.const q).mul PG.id).mul h.pg_a).mul ((h.pg_secant.sub (PG.const c)).pow 2))
    (((measurable_const.mul measurable_id).mul h.a_cont.measurable).mul
      ((h.measurable_secant.sub measurable_const).pow_const 2))
    fun r _ => by ring

/-- **The law of total variance (3.3)**, centred at an arbitrary constant `c`:
`∫₀^∞ w (m' - c)² = ∫₀^∞ w d² + ∫₀^∞ q r a w (k - c)²`. -/
lemma total_variance (c : ℝ) :
    ∫ r in Ioi 0, weight q p r * (deriv m r - c) ^ 2 =
      (∫ r in Ioi 0, weight q p r * dev m r ^ 2) +
        ∫ r in Ioi 0, weight q p r * (q * r * logSlope p r) * (secant m r - c) ^ 2 := by
  rw [← integral_add (h.integrableOn_w_dev_sq hq) (h.integrableOn_nu_sq hq c)]
  refine integral_eq_of_hasDerivAt_sub
    (g := fun r => weight q p r * (r * (secant m r - c) ^ 2)) ?_ (by simp) ?_ ?_ ?_ ?_
  · refine continuousWithinAt_Ici_zero (by simp) ?_
    have h1 : Tendsto (weight q p) (𝓝[>] 0) (𝓝 (weight q p 0)) :=
      (h.w_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 := h1.mul (h2.mul ((h.tendsto_secant_zero.sub_const c).pow 2))
    simpa using h3
  · intro r hr
    have hk := ((h.secant_hasDerivAt hr.ne').sub_const c).pow 2
    have := (h.w_hasDerivAt (q := q) r).mul ((hasDerivAt_id' r).mul hk)
    refine this.congr_deriv ?_
    have hr0 : r ≠ 0 := hr.ne'
    simp only [dev, Pi.pow_apply, Pi.mul_apply]
    field_simp
    ring
  · exact h.integrableOn_w_mul hq ((h.pg_dm.sub (PG.const c)).pow 2)
      ((h.dm_cont.measurable.sub measurable_const).pow_const 2)
  · exact (h.integrableOn_w_dev_sq hq).add (h.integrableOn_nu_sq hq c)
  · exact h.tendsto_w_mul hq (PG.id.mul ((h.pg_secant.sub (PG.const c)).pow 2))

/-- The variance of `m'`, centred at an arbitrary constant `c`. -/
lemma varW_eq (c : ℝ) :
    varW q p m = 2 * (∫ r in Ioi 0, weight q p r * dev m r ^ 2) +
      2 * (∫ r in Ioi 0, weight q p r * (q * r * logSlope p r) * (secant m r - c) ^ 2) -
        (mixMean q p m - c) ^ 2 := by
  have hI2 : IntegrableOn (fun r => weight q p r * deriv m r ^ 2) (Ioi 0) :=
    h.integrableOn_w_mul hq (h.pg_dm.pow 2) (h.dm_cont.measurable.pow_const 2)
  have hI1 := h.integrableOn_w_dm hq
  have hI0 := h.integrableOn_w hq
  have e2 : ∫ z, weight q p z * deriv m z ^ 2 = 2 * ∫ r in Ioi 0, weight q p r * deriv m r ^ 2 :=
    integral_eq_two_mul_integral_Ioi_of_even fun z => by rw [h.w_even, h.dm_even]
  have e1 : ∫ z, weight q p z * deriv m z = mixMean q p m := by
    rw [h.mixMean_eq hq]
    exact integral_eq_two_mul_integral_Ioi_of_even fun z => by rw [h.w_even, h.dm_even]
  have e3 : ∫ r in Ioi 0, weight q p r * (deriv m r - c) ^ 2 =
      (∫ r in Ioi 0, weight q p r * deriv m r ^ 2) -
        2 * c * (∫ r in Ioi 0, weight q p r * deriv m r) + c ^ 2 * ∫ r in Ioi 0, weight q p r := by
    have e : ∀ r, weight q p r * (deriv m r - c) ^ 2 = weight q p r * deriv m r ^ 2 -
        2 * c * (weight q p r * deriv m r) + c ^ 2 * weight q p r := fun r => by ring
    simp_rw [e]
    have hI1c : IntegrableOn (fun r => 2 * c * (weight q p r * deriv m r)) (Ioi 0) :=
      hI1.const_mul _
    have hI21 : IntegrableOn (fun r => weight q p r * deriv m r ^ 2 -
        2 * c * (weight q p r * deriv m r)) (Ioi 0) := hI2.sub hI1c
    have hI0c : IntegrableOn (fun r => c ^ 2 * weight q p r) (Ioi 0) := hI0.const_mul _
    rw [integral_add hI21 hI0c, integral_sub hI2 hI1c, integral_const_mul, integral_const_mul]
  have e4 := h.total_variance hq c
  have e5 := h.two_integral_w hq
  have e6 := h.mixMean_eq hq
  unfold varW
  rw [e2, e1]
  rw [e3] at e4
  linear_combination 2 * e4 - 2 * c * e6 - c ^ 2 * e5

end Hyp

end Lemma31

end BNT
