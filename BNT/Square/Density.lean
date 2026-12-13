/-
# The square (Section 7.1): projections of the uniform law on `[-1, 1]²`

For `0 < t ≤ 1` the density of `U + t V` is the trapezoid equal to `1/2` on `[-1+t, 1-t]` and
decreasing linearly to `0` at `±(1+t)`. We compute its entropy exponentials (7.1) and its
variance `(1 + t²)/3`.
-/
import BNT.Square.Defs
import BNT.BestConst.Bridge

open MeasureTheory Real Set

namespace BNT

/-- The square `[-1, 1]²` is a centrally symmetric convex body. -/
theorem isSymmConvexBody_squareBody : IsSymmConvexBody squareBody := by
  refine ⟨(convex_Icc _ _).prod (convex_Icc _ _), isCompact_Icc.prod isCompact_Icc,
    ⟨(0, 0), ?_⟩, ?_⟩
  · rw [squareBody, interior_prod_eq, interior_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [mem_Icc] at hx hy
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> linarith

/-- The square `[-1, 1]²` in `EuclideanSpace ℝ (Fin 2)` is a centrally symmetric convex body. -/
theorem isSymmConvexBody_squareBodyE : IsSymmConvexBody squareBodyE :=
  isSymmConvexBody_preimage_plane isSymmConvexBody_squareBody

/-- The square `[-1, 1]²` has area `4`. -/
theorem volume_squareBody : volume squareBody = 4 := by
  rw [squareBody, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The uniform density on the square is `1/4` on `[-1, 1]²`. -/
theorem uniformDensity_squareBody :
    uniformDensity squareBody = squareBody.indicator fun _ => (1 / 4 : ℝ) := by
  rw [uniformDensity, volume_squareBody]
  norm_num

namespace Square

/-- The piecewise linear identity behind the trapezoid: the length of
`[-t, t] ∩ [z - 1, z + 1]`. -/
lemma Trapezoid.length_eq {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (z : ℝ) :
    max (min t (z + 1) - max (-t) (z - 1)) 0 = max 0 (min (2 * t) (1 + t - |z|)) := by
  rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp only [max_def, min_def] <;>
    split_ifs <;> linarith

/-- The density of `U + t V` for `0 < t ≤ 1`: a trapezoid. -/
theorem lineDensity_eq {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (z : ℝ) :
    lineDensity (uniformDensity squareBody) t z =
      max 0 (min (1 / 2) ((1 + t - |z|) / (4 * t))) := by
  have hfun : (fun y => uniformDensity squareBody (z - t * y, y)) =
      (Icc (max (-1) ((z - 1) / t)) (min 1 ((z + 1) / t))).indicator (fun _ => (1 / 4 : ℝ)) := by
    funext y
    rw [uniformDensity_squareBody]
    simp only [indicator, squareBody, mem_prod, mem_Icc, max_le_iff, le_min_iff, div_le_iff₀ ht,
      le_div_iff₀ ht]
    congr 1
    refine propext ⟨fun h => ⟨⟨h.2.1, by linarith [h.1.2]⟩, h.2.2, by linarith [h.1.1]⟩,
      fun h => ⟨⟨by linarith [h.2.2], by linarith [h.1.2]⟩, h.1.1, h.2.1⟩⟩
  have h1 : min 1 ((z + 1) / t) = min t (z + 1) / t := by
    rw [← min_div_div_right ht.le, div_self ht.ne']
  have h2 : max (-1) ((z - 1) / t) = max (-t) (z - 1) / t := by
    rw [← max_div_div_right ht.le, neg_div, div_self ht.ne']
  have h3 : max 0 (min (1 / 2) ((1 + t - |z|) / (4 * t))) =
      max 0 (min (2 * t) (1 + t - |z|)) / (4 * t) := by
    have h4t : (0 : ℝ) ≤ 4 * t := by positivity
    rw [← max_div_div_right h4t, zero_div, ← min_div_div_right h4t]
    congr 2
    rw [eq_div_iff (by positivity)]
    ring
  rw [lineDensity, hfun, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc, h1, h2, h3, ← Trapezoid.length_eq ht ht1, ← sub_div, smul_eq_mul]
  have h5 : max (min t (z + 1) - max (-t) (z - 1)) 0 / t =
      max ((min t (z + 1) - max (-t) (z - 1)) / t) 0 := by
    rw [← max_div_div_right ht.le, zero_div]
  rw [← h5]
  field_simp

/-- The density of `U`. -/
theorem lineDensity_zero_eq (z : ℝ) :
    lineDensity (uniformDensity squareBody) 0 z =
      (Icc (-1 : ℝ) 1).indicator (fun _ => 1 / 2) z := by
  rw [lineDensity_zero, uniformDensity_squareBody]
  by_cases hz : z ∈ Icc (-1 : ℝ) 1
  · have : (fun y => squareBody.indicator (fun _ => (1 / 4 : ℝ)) (z, y)) =
        (Icc (-1 : ℝ) 1).indicator (fun _ => (1 / 4 : ℝ)) := by
      funext y
      simp only [indicator, squareBody, mem_prod, hz, true_and]
    rw [this, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
      indicator_of_mem hz]
    norm_num
  · have : (fun y => squareBody.indicator (fun _ => (1 / 4 : ℝ)) (z, y)) = fun _ => 0 := by
      funext y
      simp only [indicator, squareBody, mem_prod, hz, false_and, ite_false]
    rw [this, indicator_of_notMem hz]
    simp

/-! ### Integrals of functions of the trapezoid -/

/-- Integration over the plateau and the two sloping sides of the trapezoid: for continuous `g`
with `g 0 = 0`, `∫ g(p_t) = 2 (1 - t) g(1/2) + 8 t ∫₀^{1/2} g`. -/
theorem Trapezoid.integral_comp {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) :
    ∫ z, g (max 0 (min (1 / 2) ((1 + t - |z|) / (4 * t)))) =
      2 * ((1 - t) * g (1 / 2) + 4 * t * ∫ u in (0 : ℝ)..1 / 2, g u) := by
  have h4t : (0 : ℝ) < 4 * t := by positivity
  rw [integral_comp_abs (f := fun x => g (max 0 (min (1 / 2) ((1 + t - x) / (4 * t)))))]
  congr 1
  have hcont : Continuous fun x : ℝ => g (max 0 (min (1 / 2) ((1 + t - x) / (4 * t)))) := by
    fun_prop
  have hzero : ∀ x ∈ Ioi (0 : ℝ) \ Ioc 0 (1 + t),
      g (max 0 (min (1 / 2) ((1 + t - x) / (4 * t)))) = 0 := by
    intro x hx
    have hx' : 1 + t < x := by
      by_contra hcon
      exact hx.2 ⟨hx.1, not_lt.1 hcon⟩
    rw [max_eq_left, hg0]
    exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h4t.le)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hzero,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 - t)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  congr 1
  · rw [intervalIntegral.integral_congr (g := fun _ => g (1 / 2)), intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    dsimp only
    rw [min_eq_left, max_eq_right (by norm_num)]
    rw [le_div_iff₀ h4t]
    linarith [hx.2]
  · rw [intervalIntegral.integral_congr
        (g := fun x => (fun u => g u) ((1 + t) / (4 * t) - x / (4 * t))),
      intervalIntegral.integral_comp_sub_div _ h4t.ne', smul_eq_mul]
    · congr 2
      · field_simp
        ring
      · field_simp
        ring
    · intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      dsimp only
      rw [← sub_div, min_eq_right, max_eq_right]
      · exact div_nonneg (by linarith [hx.2]) h4t.le
      · rw [div_le_iff₀ h4t]
        linarith [hx.1]

/-- The integral of a function of the density of `U + t V`, for `0 ≤ t ≤ 1`. -/
theorem integral_comp_lineDensity {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ z, g (lineDensity (uniformDensity squareBody) t z) =
      2 * ((1 - t) * g (1 / 2) + 4 * t * ∫ u in (0 : ℝ)..1 / 2, g u) := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · have : (fun z => g (lineDensity (uniformDensity squareBody) 0 z)) =
        (Icc (-1 : ℝ) 1).indicator fun _ => g (1 / 2) := by
      funext z
      rw [lineDensity_zero_eq]
      by_cases hz : z ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, hg0]
    rw [this, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
    norm_num
  · simp_rw [lineDensity_eq ht0 ht.2]
    exact Trapezoid.integral_comp hg hg0 ht0 ht.2

/-- `-(1/2) log (1/2) = (log 2)/2`. -/
lemma Trapezoid.negMulLog_half : negMulLog (1 / 2) = Real.log 2 / 2 := by
  rw [negMulLog, one_div, Real.log_inv]
  ring

/-- `∫₀^{1/2} -u log u du = (log 2)/8 + 1/16`. -/
lemma Trapezoid.integral_negMulLog_half :
    ∫ u in (0 : ℝ)..1 / 2, negMulLog u = Real.log 2 / 8 + 1 / 16 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := 1 / 2)
    (f := fun u => u * negMulLog u / 2 + u ^ 2 / 4) (f' := negMulLog) (by norm_num)
    (by have := continuous_negMulLog; fun_prop) ?_ (continuous_negMulLog.intervalIntegrable _ _)
  · rw [h, Trapezoid.negMulLog_half]
    norm_num
    ring
  · intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 : HasDerivAt (fun u : ℝ => u * negMulLog u / 2 + u ^ 2 / 4)
        ((1 * negMulLog x + x * (-Real.log x - 1)) / 2 + (2 : ℕ) * x ^ (2 - 1) / 4) x :=
      (((hasDerivAt_id' x).mul (hasDerivAt_negMulLog hx0)).div_const 2).add
        ((hasDerivAt_pow 2 x).div_const 4)
    convert h1 using 1
    simp only [negMulLog]
    push_cast
    ring

/-- `λ_q t > -1` for `0 ≤ t ≤ 1`, so that `1 + λ_q t > 0`. -/
lemma Trapezoid.one_add_lam_mul_pos {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 + lam q * t := by
  have h1q : 0 < 1 + q := by linarith
  have : 1 + lam q * t = (1 + q + (1 - q) * t) / (1 + q) := by
    rw [lam]
    field_simp
  rw [this]
  apply div_pos _ h1q
  nlinarith [ht.1, ht.2, mul_nonneg hq.le (sub_nonneg.2 ht.2)]

/-- (7.1): `N_q(U + t V) = 2 (1 + λ_q t)^{1/(1-q)}` for `0 ≤ t ≤ 1` (and `2 e^{t/2}` at
`q = 1`). -/
theorem entropyPow_lineDensity {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    entropyPow q (lineDensity (uniformDensity squareBody) t) = 2 * pow q t := by
  by_cases hq1 : q = 1
  · subst hq1
    rw [entropyPow, ite_eq_left rfl, pow, ite_eq_left rfl,
      integral_comp_lineDensity continuous_negMulLog negMulLog_zero ht,
      Trapezoid.integral_negMulLog_half, Trapezoid.negMulLog_half,
      show 2 * ((1 - t) * (Real.log 2 / 2) + 4 * t * (Real.log 2 / 8 + 1 / 16)) =
        Real.log 2 + t / 2 by ring, Real.exp_add, Real.exp_log two_pos]
  · have h1q : 0 < 1 + q := by linarith
    have hpos := Trapezoid.one_add_lam_mul_pos hq ht
    rw [entropyPow, ite_eq_right hq1, pow, ite_eq_right hq1,
      integral_comp_lineDensity (g := fun x => x ^ q) (continuous_rpow_const hq.le)
        (zero_rpow hq.ne') ht, integral_rpow (Or.inl (by linarith)),
      zero_rpow (by linarith), sub_zero, rpow_add_one (by norm_num)]
    have h2 : (2 : ℝ) ^ (1 - q) = 2 * (1 / 2) ^ q := by
      rw [rpow_sub two_pos, rpow_one, one_div, inv_rpow two_pos.le]
      rfl
    have h3 : 2 * ((1 - t) * (1 / 2 : ℝ) ^ q + 4 * t * ((1 / 2 : ℝ) ^ q * (1 / 2) / (q + 1))) =
        (2 : ℝ) ^ (1 - q) * (1 + lam q * t) := by
      rw [h2, lam]
      field_simp
      ring
    rw [h3, mul_rpow (rpow_nonneg two_pos.le _) hpos.le, ← rpow_mul two_pos.le,
      mul_inv_cancel₀ (sub_ne_zero.2 (Ne.symm hq1)), rpow_one]

/-! ### Variance -/

/-- The moments of the uniform law on the square factorize. -/
lemma planarMoment_squareBody (i j : ℕ) :
    planarMoment (uniformDensity squareBody) i j =
      1 / 4 * ((∫ x in (-1 : ℝ)..1, x ^ i) * ∫ y in (-1 : ℝ)..1, y ^ j) := by
  rw [planarMoment, uniformDensity_squareBody]
  have : (fun x : ℝ × ℝ =>
      x.1 ^ i * x.2 ^ j * squareBody.indicator (fun _ => (1 / 4 : ℝ)) x) =
      squareBody.indicator fun x => (1 / 4 : ℝ) * (x.1 ^ i * x.2 ^ j) := by
    funext x
    by_cases hx : x ∈ squareBody
    · rw [indicator_of_mem hx, indicator_of_mem hx, mul_comm]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  rw [this, squareBody, integral_indicator (measurableSet_Icc.prod measurableSet_Icc),
    integral_const_mul, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ => x ^ i) (fun y : ℝ => y ^ j),
    intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]

/-- `Var (U + t V) = (1 + t²)/3`. -/
theorem stdDev_lineDensity (t : ℝ) :
    stdDev (lineDensity (uniformDensity squareBody) t) = √((1 + t ^ 2) / 3) := by
  rw [isSymmConvexBody_squareBody.isEvenLogConcaveDensity.stdDev_lineDensity,
    planarMoment_squareBody, planarMoment_squareBody, planarMoment_squareBody]
  simp only [integral_pow]
  congr 1
  norm_num
  ring

/-- `N_∞(U + t V) = 2` for `0 ≤ t ≤ 1`: the maximal density is `1/2`. -/
theorem entropyPowTop_lineDensity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    entropyPowTop (lineDensity (uniformDensity squareBody) t) = 2 := by
  rw [isSymmConvexBody_squareBody.isEvenLogConcaveDensity.entropyPowTop_lineDensity]
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [lineDensity_zero_eq, indicator_of_mem (by norm_num)]
    norm_num
  · rw [lineDensity_eq ht0 ht.2, abs_zero, sub_zero, min_eq_left, max_eq_right (by norm_num)]
    · norm_num
    · rw [le_div_iff₀ (by positivity)]
      linarith [ht.2]

end Square
end BNT
