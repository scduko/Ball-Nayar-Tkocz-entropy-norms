/-
# Chord bodies: derivatives of the power and entropy integrals

The differentiation lemma for integrals of functions of the lengths of the sheared chords is
specialised to `Ψ(u) = u^q` and to `Ψ(u) = -c u log(c u)`. Both are Lipschitz with respect to
relative variations of the argument: if `|u - v| ≤ ε min(u, v)`, then `|Ψ(u) - Ψ(v)| ≤ C ε` on
bounded sets.
-/
import BNT.Planar.ChordVariation.Deriv

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace ChordVar

lemma log_sub_log_le {u v ε : ℝ} (hu : 0 < u) (hv : 0 < v) (h1 : v - u ≤ ε * u) :
    log v - log u ≤ ε := by
  have h3 : log v - log u = log (v / u) := (Real.log_div hv.ne' hu.ne').symm
  have h4 := Real.log_le_sub_one_of_pos (div_pos hv hu)
  have h5 : v / u - 1 ≤ ε := by
    rw [div_sub_one hu.ne', div_le_iff₀ hu]
    exact h1
  linarith

lemma abs_log_sub_le {u v ε : ℝ} (hu : 0 < u) (hv : 0 < v) (h1 : |u - v| ≤ ε * u)
    (h2 : |u - v| ≤ ε * v) : |log u - log v| ≤ ε := by
  rw [abs_le]
  constructor
  · linarith [log_sub_log_le hu hv (by linarith [(abs_le.1 h1).1])]
  · exact log_sub_log_le hv hu (by linarith [(abs_le.1 h2).2])

lemma rpow_sub_le_aux {q M u v ε : ℝ} (hq : 0 < q) (hu : 0 < u) (huv : u ≤ v) (hvM : v ≤ M)
    (h1 : v - u ≤ ε * u) : v ^ q - u ^ q ≤ q * M ^ q * ε := by
  have hv : 0 < v := hu.trans_le huv
  have hε : 0 ≤ ε := by
    by_contra hc
    rw [not_le] at hc
    nlinarith
  have h2 : log v - log u ≤ ε := log_sub_log_le hu hv h1
  have h3 : u ^ q = v ^ q * exp (-(q * (log v - log u))) := by
    rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hv, ← Real.exp_add]
    congr 1
    ring
  have h4 : 1 - q * ε ≤ exp (-(q * (log v - log u))) := by
    have h5 := Real.add_one_le_exp (-(q * (log v - log u)))
    have h6 : q * (log v - log u) ≤ q * ε := mul_le_mul_of_nonneg_left h2 hq.le
    linarith
  have h5 : 0 ≤ v ^ q := (Real.rpow_pos_of_pos hv q).le
  have h6 : v ^ q ≤ M ^ q := Real.rpow_le_rpow hv.le hvM hq.le
  have h7 : v ^ q * (1 - q * ε) ≤ v ^ q * exp (-(q * (log v - log u))) :=
    mul_le_mul_of_nonneg_left h4 h5
  have h8 : v ^ q * (q * ε) ≤ M ^ q * (q * ε) :=
    mul_le_mul_of_nonneg_right h6 (mul_nonneg hq.le hε)
  rw [h3]
  linarith

/-- Powers are Lipschitz with respect to relative variations of the argument. -/
lemma rpow_sub_le {q M u v ε : ℝ} (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) (huM : u ≤ M)
    (hvM : v ≤ M) (h1 : |u - v| ≤ ε * u) (h2 : |u - v| ≤ ε * v) :
    |u ^ q - v ^ q| ≤ q * M ^ q * ε := by
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hu.le huv hq.le))]
    exact rpow_sub_le_aux hq hu huv hvM (by linarith [(abs_le.1 h1).1])
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hv.le hvu hq.le))]
    exact rpow_sub_le_aux hq hv hvu huM (by linarith [(abs_le.1 h2).2])

lemma mul_abs_log_le {M u : ℝ} (hu : 0 < u) (huM : u ≤ M) : u * |log u| ≤ 1 + M ^ 2 := by
  rcases le_total u 1 with h1 | h1
  · have h2 := (Real.abs_log_mul_self_lt u hu h1).le
    rw [abs_mul, abs_of_pos hu, mul_comm] at h2
    nlinarith [sq_nonneg M]
  · have h2 : 0 ≤ log u := Real.log_nonneg h1
    have h3 := Real.log_le_sub_one_of_pos hu
    rw [abs_of_nonneg h2]
    nlinarith

/-- The function `-u log u` is Lipschitz with respect to relative variations of the argument. -/
lemma negMulLog_sub_le {M u v ε : ℝ} (hu : 0 < u) (hv : 0 < v) (huM : u ≤ M) (hvM : v ≤ M)
    (h1 : |u - v| ≤ ε * u) (h2 : |u - v| ≤ ε * v) :
    |negMulLog u - negMulLog v| ≤ (1 + M ^ 2 + M) * ε := by
  have hε : 0 ≤ ε := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [abs_nonneg (u - v)]
  have h3 : negMulLog u - negMulLog v = -((u - v) * log u + v * (log u - log v)) := by
    simp only [negMulLog]
    ring
  rw [h3, abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hv]
  have h4 := abs_log_sub_le hu hv h1 h2
  have h5 := mul_abs_log_le hu huM
  have h6 : |u - v| * |log u| ≤ ε * (1 + M ^ 2) :=
    calc |u - v| * |log u| ≤ ε * u * |log u| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = ε * (u * |log u|) := by ring
      _ ≤ ε * (1 + M ^ 2) := mul_le_mul_of_nonneg_left h5 hε
  have h7 : v * |log u - log v| ≤ M * ε := mul_le_mul hvM h4 (abs_nonneg _) (hv.le.trans hvM)
  linarith

variable {R Λ : ℝ} {a g : ℝ → ℝ} {t t₀ : ℝ}

namespace Setup

lemma intervalIntegrable_of_bdd (h : Setup R Λ a g) {f : ℝ → ℝ} {B : ℝ} (hf : Measurable f)
    (hb : ∀ x, |x| < R → |f x| ≤ B) : IntervalIntegrable f volume (-R) R := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := B) measure_Ioc_lt_top.ne hf.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [h.ae_mem_Ioo] with x hx hxI
  exact hb x (abs_lt.2 (hx hxI))

lemma rpow_Dfun_le (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) {q : ℝ} (hq : 0 < q) {x : ℝ}
    (hx : |x| < R) : |Dfun g t x ^ q| ≤ (4 * (g 0 + Λ * R)) ^ q := by
  have hD : 0 < Dfun g t x := (h.Dfun_pos_iff ht).2 hx
  rw [abs_of_pos (Real.rpow_pos_of_pos hD q)]
  exact Real.rpow_le_rpow hD.le ((le_abs_self _).trans (h.Dfun_le_bound ht hx.le)) hq.le

/-- The derivative in `t` of `∫ D_t(x)^q w(x) dx`. -/
lemma hasDerivAt_integral_rpow (h : Setup R Λ a g) (ht : |t₀| * Λ < 1 / 4) {q : ℝ} (hq : 0 < q)
    {w : ℝ → ℝ} {W : ℝ} (hwm : Measurable w) (hwb : ∀ x, |w x| ≤ W) :
    HasDerivAt (fun t => ∫ x in (-R)..R, Dfun g t x ^ q * w x)
      (-(q * ∫ x in (-R)..R, Dfun g t₀ x ^ q * lowSlope a g t₀ x * w x)) t₀ := by
  have key := (h.hasDerivAt_integral_Dfun ht (Ψ := fun u => u ^ q)
    (Ψ' := fun u => q * u ^ (q - 1)) (B := (4 * (g 0 + Λ * R)) ^ q)
    (C := q * (4 * (g 0 + Λ * R)) ^ q) (measurable_id.pow_const q)
    ((measurable_id.pow_const (q - 1)).const_mul q)
    (fun u hu => Real.hasDerivAt_rpow_const (Or.inl hu.ne'))
    (fun u hu huM => by
      rw [abs_of_pos (Real.rpow_pos_of_pos hu q)]
      exact Real.rpow_le_rpow hu.le huM hq.le)
    (fun u v ε hu hv huM hvM h1 h2 => rpow_sub_le hq hu hv huM hvM h1 h2) hwm hwb).2
  convert key using 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by linarith [h.R_pos])] at hx
  have hD := h.Dfun_nonneg ht.le (abs_le.2 hx)
  rcases hD.eq_or_lt with hD | hD
  · simp only [← hD, Real.zero_rpow hq.ne']
    ring
  · rw [Real.rpow_sub_one hD.ne']
    field_simp

/-- The derivative in `t` of `∫ -c D_t(x) log(c D_t(x)) w(x) dx`. -/
lemma hasDerivAt_integral_negMulLog (h : Setup R Λ a g) (ht : |t₀| * Λ < 1 / 4) {c : ℝ}
    (hc : 0 < c) {w : ℝ → ℝ} {W : ℝ} (hwm : Measurable w) (hwb : ∀ x, |w x| ≤ W) :
    HasDerivAt (fun t => ∫ x in (-R)..R, negMulLog (c * Dfun g t x) * w x)
      (∫ x in (-R)..R,
        c * Dfun g t₀ x * (log (c * Dfun g t₀ x) + 1) * lowSlope a g t₀ x * w x) t₀ := by
  have key := (h.hasDerivAt_integral_Dfun ht (Ψ := fun u => negMulLog (c * u))
    (Ψ' := fun u => c * (-log (c * u) - 1)) (B := 1 + (c * (4 * (g 0 + Λ * R))) ^ 2)
    (C := 1 + (c * (4 * (g 0 + Λ * R))) ^ 2 + c * (4 * (g 0 + Λ * R)))
    (Real.continuous_negMulLog.measurable.comp (measurable_id.const_mul c))
    (((Real.measurable_log.comp (measurable_id.const_mul c)).neg.sub measurable_const).const_mul c)
    (fun u hu => by
      have h1 : HasDerivAt (fun u => negMulLog (c * u)) ((-log (c * u) - 1) * (c * 1)) u :=
        (Real.hasDerivAt_negMulLog (mul_pos hc hu).ne').comp u ((hasDerivAt_id u).const_mul c)
      convert h1 using 1
      ring)
    (fun u hu huM => by
      have h1 := mul_abs_log_le (mul_pos hc hu) (mul_le_mul_of_nonneg_left huM hc.le)
      rwa [negMulLog, abs_mul, abs_neg, abs_of_pos (mul_pos hc hu)])
    (fun u v ε hu hv huM hvM h1 h2 => by
      have h3 : |c * u - c * v| = c * |u - v| := by rw [← mul_sub, abs_mul, abs_of_pos hc]
      refine negMulLog_sub_le (mul_pos hc hu) (mul_pos hc hv)
        (mul_le_mul_of_nonneg_left huM hc.le) (mul_le_mul_of_nonneg_left hvM hc.le) ?_ ?_
      · rw [h3]
        nlinarith
      · rw [h3]
        nlinarith) hwm hwb).2
  convert key using 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

end Setup

end ChordVar

end BNT
