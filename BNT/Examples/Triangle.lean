/-
# What fails without symmetry: the deficit (Section 9.2)

Let `(Z, Y)` be uniform on the triangle with vertices `(0,0)`, `(1,0)`, `(0,1)`. For `0 < t < 1`
the density of `Z + t Y` is `2z/t` on `(0, t)` and `2(1-z)/(1-t)` on `(t, 1)`, so
`∫ p_t^q = 2^q/(q+1)` and `h(Z + t Y) = 1/2 - log 2`: the entropy exponential `N_q(Z + t Y)` is
constant on `(0, 1)` for every finite positive `q`. Since the standard deviation is strictly
convex there, no positive deficit constant is possible without symmetry, even for planar uniform
laws.
-/
import BNT.BestConst.Defs

open MeasureTheory Real Set

namespace BNT

namespace Triangle

/-- The triangle with vertices `(0,0)`, `(1,0)`, `(0,1)`. -/
def body : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

/-! ### The triangle and its area -/

lemma convex_body : Convex ℝ body := by
  intro x hx y hy a b ha hb hab
  simp only [body, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨by positivity, by positivity, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb]

lemma measurableSet_body : MeasurableSet body := by
  have h1 : IsClosed {x : ℝ × ℝ | 0 ≤ x.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {x : ℝ × ℝ | 0 ≤ x.2} := isClosed_le continuous_const continuous_snd
  have h3 : IsClosed {x : ℝ × ℝ | x.1 + x.2 ≤ 1} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  exact (h1.inter (h2.inter h3)).measurableSet

/-- The triangle has area `1/2`. -/
lemma volume_body : volume body = ENNReal.ofReal (1 / 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_body]
  have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' body) =
      (Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have : Prod.mk x ⁻¹' body = Icc 0 (1 - x) := by
        ext y
        simp only [body, mem_preimage, mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨-, h2, h3⟩
          exact ⟨h2, by linarith⟩
        · rintro ⟨h2, h3⟩
          exact ⟨hx.1, h2, by linarith⟩
      rw [this, Real.volume_Icc, Set.indicator_of_mem hx, sub_zero]
    · have : Prod.mk x ⁻¹' body = ∅ := by
        ext y
        simp only [body, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩
        exact hx ⟨h1, by linarith⟩
      rw [this, Set.indicator_of_notMem hx, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    norm_num
  · exact (by fun_prop : Continuous fun x : ℝ => 1 - x).continuousOn.integrableOn_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => by
      simp only [Pi.zero_apply]; linarith [hx.2])

/-- The uniform density on the triangle is `2` on the triangle and `0` outside. -/
lemma uniformDensity_body (x : ℝ × ℝ) :
    uniformDensity body x = body.indicator (fun _ => (2 : ℝ)) x := by
  simp [uniformDensity, volume_body]

/-- The uniform density on the triangle is log-concave. -/
theorem isLogConcave_uniformDensity : IsLogConcave (uniformDensity body) := by
  have hnn : ∀ w, 0 ≤ uniformDensity body w := fun w => by
    rw [uniformDensity_body]
    exact Set.indicator_nonneg (fun _ _ => zero_le_two) w
  refine ⟨hnn, fun x y θ h0 h1 => ?_⟩
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · simp
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · simp
  by_cases hx : x ∈ body
  · by_cases hy : y ∈ body
    · have hxy : (1 - θ) • x + θ • y ∈ body := convex_body hx hy (by linarith) h0 (by ring)
      rw [uniformDensity_body, uniformDensity_body, uniformDensity_body, Set.indicator_of_mem hx,
        Set.indicator_of_mem hy, Set.indicator_of_mem hxy, ← Real.rpow_add two_pos]
      simp
    · rw [uniformDensity_body y, Set.indicator_of_notMem hy, Real.zero_rpow h0'.ne', mul_zero]
      exact hnn _
  · rw [uniformDensity_body x, Set.indicator_of_notMem hx, Real.zero_rpow (by linarith), zero_mul]
    exact hnn _

/-- The uniform density on the triangle has total mass `1`. -/
theorem integral_uniformDensity : ∫ x, uniformDensity body x = 1 := by
  simp_rw [uniformDensity_body]
  rw [integral_indicator_const _ measurableSet_body, Measure.real, volume_body,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-! ### The density of `Z + t Y` -/

/-- The density of `Z + t Y` for `0 < t < 1`. -/
theorem lineDensity_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    lineDensity (uniformDensity body) t z =
      if z ∈ Icc (0 : ℝ) t then 2 * z / t
      else if z ∈ Ioc t 1 then 2 * (1 - z) / (1 - t) else 0 := by
  obtain ⟨ht0, ht1⟩ := ht
  have h1t : 0 < 1 - t := by linarith
  have hfun : (fun y => uniformDensity body (z - t * y, y)) =
      (Icc 0 (min (z / t) ((1 - z) / (1 - t)))).indicator (fun _ => (2 : ℝ)) := by
    funext y
    rw [uniformDensity_body]
    have hmem : (z - t * y, y) ∈ body ↔ y ∈ Icc 0 (min (z / t) ((1 - z) / (1 - t))) := by
      simp only [body, mem_ofPred_eq, mem_Icc, le_min_iff, le_div_iff₀ ht0, le_div_iff₀ h1t]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, by linarith, by linarith⟩
      · rintro ⟨h2, h1, h3⟩
        exact ⟨by linarith, h2, by linarith⟩
    by_cases hy : y ∈ Icc 0 (min (z / t) ((1 - z) / (1 - t)))
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.2 hy)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun h => hy (hmem.1 h))]
  rw [lineDensity, hfun, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,
    smul_eq_mul, sub_zero]
  split_ifs with h1 h2
  · have hm : min (z / t) ((1 - z) / (1 - t)) = z / t :=
      min_eq_left (by rw [div_le_div_iff₀ ht0 h1t]; nlinarith [h1.1, h1.2])
    rw [hm, max_eq_left (div_nonneg h1.1 ht0.le)]
    ring
  · have hm : min (z / t) ((1 - z) / (1 - t)) = (1 - z) / (1 - t) :=
      min_eq_right (by rw [div_le_div_iff₀ h1t ht0]; nlinarith [h2.1, h2.2])
    rw [hm, max_eq_left (div_nonneg (by linarith [h2.2]) h1t.le)]
    ring
  · have hm : min (z / t) ((1 - z) / (1 - t)) ≤ 0 := by
      by_cases hz : z < 0
      · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg hz.le ht0.le)
      · have hzt : t < z := by
          by_contra h
          exact h1 ⟨not_lt.1 hz, not_lt.1 h⟩
        have hz1 : 1 < z := by
          by_contra h
          exact h2 ⟨hzt, not_lt.1 h⟩
        exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h1t.le)
    rw [max_eq_right hm, zero_mul]

/-- The integral of a function given piecewise on `[0, t]` and `(t, 1]`, vanishing elsewhere. -/
lemma integral_piecewise {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 t)) (hb : ContinuousOn b (Icc t 1)) :
    ∫ z, (if z ∈ Icc (0 : ℝ) t then a z else if z ∈ Ioc t 1 then b z else 0) =
      (∫ z in (0 : ℝ)..t, a z) + ∫ z in t..1, b z := by
  have hfun : (fun z => if z ∈ Icc (0 : ℝ) t then a z else if z ∈ Ioc t 1 then b z else 0) =
      fun z => (Icc (0 : ℝ) t).indicator a z + (Ioc t 1).indicator b z := by
    funext z
    by_cases h1 : z ∈ Icc (0 : ℝ) t
    · have h2 : z ∉ Ioc t 1 := fun h => absurd h1.2 (not_le.2 h.1)
      rw [ite_eq_left h1, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
    · by_cases h2 : z ∈ Ioc t 1
      · rw [ite_eq_right h1, ite_eq_left h2, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          zero_add]
      · rw [ite_eq_right h1, ite_eq_right h2, Set.indicator_of_notMem h1,
          Set.indicator_of_notMem h2, zero_add]
  have ia : IntegrableOn a (Icc 0 t) := ha.integrableOn_Icc
  have ib : IntegrableOn b (Ioc t 1) := hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [hfun, integral_add (ia.integrable_indicator measurableSet_Icc)
    (ib.integrable_indicator measurableSet_Ioc), integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.2.le]

/-- For `0 < t < 1` and `f 0 = 0`, `∫ f (p_t) = ∫₀¹ f (2u) du` does not depend on `t`. -/
lemma integral_comp_lineDensity {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : f 0 = 0) :
    ∫ z, f (lineDensity (uniformDensity body) t z) = ∫ u in (0 : ℝ)..1, f (2 * u) := by
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hfun : (fun z => f (lineDensity (uniformDensity body) t z)) = fun z =>
      if z ∈ Icc (0 : ℝ) t then f (2 * (z / t))
      else if z ∈ Ioc t 1 then f (2 * (1 / (1 - t) - z / (1 - t))) else 0 := by
    funext z
    rw [lineDensity_eq ht]
    split_ifs
    · congr 1; ring
    · congr 1; ring
    · exact hf0
  rw [hfun, integral_piecewise ht (by fun_prop) (by fun_prop),
    intervalIntegral.integral_comp_div (fun u => f (2 * u)) ht.1.ne',
    intervalIntegral.integral_comp_sub_div (fun u => f (2 * u)) h1t.ne' (1 / (1 - t))]
  have e1 : (0 : ℝ) / t = 0 := zero_div t
  have e2 : t / t = 1 := div_self ht.1.ne'
  have e3 : 1 / (1 - t) - 1 / (1 - t) = 0 := sub_self _
  have e4 : 1 / (1 - t) - t / (1 - t) = 1 := by field_simp
  rw [e1, e2, e3, e4, smul_eq_mul, smul_eq_mul]
  ring

lemma integral_rpow_two_mul {q : ℝ} (hq : 0 < q) :
    ∫ u in (0 : ℝ)..1, (2 * u) ^ q = 2 ^ q / (q + 1) := by
  have h : ∀ u ∈ Set.uIcc (0 : ℝ) 1, (2 * u) ^ q = 2 ^ q * u ^ q := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact Real.mul_rpow (by norm_num) hu.1
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    Real.zero_rpow (by linarith : q + 1 ≠ 0)]
  ring

lemma integral_negMulLog_two_mul :
    ∫ u in (0 : ℝ)..1, Real.negMulLog (2 * u) = 1 / 2 - Real.log 2 := by
  have hcont : Continuous
      (fun u : ℝ => -(u / 2 * ((2 * u) * Real.log (2 * u))) + u ^ 2 / 2) := by
    have h := Real.continuous_mul_log.comp
      (continuous_const.mul continuous_id : Continuous fun u : ℝ => 2 * u)
    exact ((continuous_id.div_const 2).mul h).neg.add ((continuous_pow 2).div_const 2)
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun u : ℝ => -(u / 2 * ((2 * u) * Real.log (2 * u))) + u ^ 2 / 2)
      (Real.negMulLog (2 * u)) u := by
    intro u hu
    have hu0 : u ≠ 0 := hu.1.ne'
    have h1 : HasDerivAt (fun u : ℝ => Real.log (2 * u)) u⁻¹ u := by
      have h := (Real.hasDerivAt_log (mul_ne_zero two_ne_zero hu0)).comp u
        ((hasDerivAt_id u).const_mul 2)
      convert h using 1
      · rfl
      · field_simp
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    have h3 := (h2.mul h1).neg.add (h2.div_const 2)
    convert h3 using 1
    · funext v
      simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
      ring
    · rw [Real.negMulLog]
      field_simp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont.continuousOn hderiv
    ((Real.continuous_negMulLog.comp (by fun_prop)).intervalIntegrable _ _)]
  simp
  ring

/-- The constant value of `N_q(Z + t Y)` on `0 < t < 1`. -/
noncomputable def const (q : ℝ) : ℝ :=
  if q = 1 then Real.exp (1 / 2) / 2 else (2 ^ q / (q + 1)) ^ (1 - q)⁻¹

/-- `N_q(Z + t Y)` is constant on `0 < t < 1`. -/
theorem entropyPow_lineDensity {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    entropyPow q (lineDensity (uniformDensity body) t) = const q := by
  unfold entropyPow const
  split_ifs with hq1
  · rw [integral_comp_lineDensity ht Real.continuous_negMulLog Real.negMulLog_zero,
      integral_negMulLog_two_mul, Real.exp_sub, Real.exp_log two_pos]
  · rw [integral_comp_lineDensity ht (f := fun x => x ^ q) (Real.continuous_rpow_const hq.le)
      (Real.zero_rpow hq.ne'), integral_rpow_two_mul hq]

/-- `Var (Z + t Y) = (1 - t + t²)/18`. -/
theorem stdDev_lineDensity {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    stdDev (lineDensity (uniformDensity body) t) = √((1 - t + t ^ 2) / 18) := by
  have ht0 : t ≠ 0 := ht.1.ne'
  have h1t : 1 - t ≠ 0 := by linarith [ht.2]
  have hm2 : ∫ z, z ^ 2 * lineDensity (uniformDensity body) t z = (1 + t + t ^ 2) / 6 := by
    have hfun : (fun z => z ^ 2 * lineDensity (uniformDensity body) t z) = fun z =>
        if z ∈ Icc (0 : ℝ) t then 2 / t * z ^ 3
        else if z ∈ Ioc t 1 then 2 / (1 - t) * (z ^ 2 - z ^ 3) else 0 := by
      funext z
      rw [lineDensity_eq ht]
      split_ifs <;> ring
    have i1 : ∫ z in (0 : ℝ)..t, 2 / t * z ^ 3 = 2 / t * (t ^ 4 / 4) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    have i2 : ∫ z in t..1, 2 / (1 - t) * (z ^ 2 - z ^ 3) =
        2 / (1 - t) * ((1 - t ^ 3) / 3 - (1 - t ^ 4) / 4) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_pow]
      norm_num
    rw [hfun, integral_piecewise ht (by fun_prop) (by fun_prop), i1, i2]
    field_simp
    ring
  have hm1 : ∫ z, z * lineDensity (uniformDensity body) t z = (1 + t) / 3 := by
    have hfun : (fun z => z * lineDensity (uniformDensity body) t z) = fun z =>
        if z ∈ Icc (0 : ℝ) t then 2 / t * z ^ 2
        else if z ∈ Ioc t 1 then 2 / (1 - t) * (z ^ 1 - z ^ 2) else 0 := by
      funext z
      rw [lineDensity_eq ht]
      split_ifs <;> ring
    have i1 : ∫ z in (0 : ℝ)..t, 2 / t * z ^ 2 = 2 / t * (t ^ 3 / 3) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    have i2 : ∫ z in t..1, 2 / (1 - t) * (z ^ 1 - z ^ 2) =
        2 / (1 - t) * ((1 - t ^ 2) / 2 - (1 - t ^ 3) / 3) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_pow]
      norm_num
    rw [hfun, integral_piecewise ht (by fun_prop) (by fun_prop), i1, i2]
    field_simp
    ring
  rw [stdDev, hm2, hm1]
  congr 1
  ring

/-- **No positive deficit constant without symmetry**: for the uniform law on a triangle and any
`c > 0`, `N_q - c σ` is not convex along the line of projections `Z + t Y`. -/
theorem not_lineConvex {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    ¬ LineConvex q c (uniformDensity body) := by
  intro h
  have h14 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h34 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have key := h.2 (mem_univ (1 / 4 : ℝ)) (mem_univ (3 / 4 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have em : (1 / 2 : ℝ) * (1 / 4) + 1 / 2 * (3 / 4) = 1 / 2 := by norm_num
  have e1 : ((1 : ℝ) - 1 / 4 + (1 / 4) ^ 2) / 18 = 13 / 288 := by norm_num
  have e2 : ((1 : ℝ) - 1 / 2 + (1 / 2) ^ 2) / 18 = 12 / 288 := by norm_num
  have e3 : ((1 : ℝ) - 3 / 4 + (3 / 4) ^ 2) / 18 = 13 / 288 := by norm_num
  simp only [smul_eq_mul] at key
  rw [em, entropyPow_lineDensity hq h14, entropyPow_lineDensity hq h12,
    entropyPow_lineDensity hq h34, stdDev_lineDensity h14, stdDev_lineDensity h12,
    stdDev_lineDensity h34, e1, e2, e3] at key
  have hlt : √(12 / 288 : ℝ) < √(13 / 288) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith [mul_pos hc (sub_pos.2 hlt)]

end Triangle

end BNT
