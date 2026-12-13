/-
# The deficit bound (Theorem 1.1, inequality (1.3)) for planar pairs

If `(Z, Y)` has a centrally symmetric log-concave density on `ℝ²` and `0 < q < ∞`, then
`N_q(Z) + N_q(Y) - N_q(Z + Y) ≥ c_q (σ(Z) + σ(Y) - σ(Z + Y))` with the explicit constant `c_q` of
(5.10) (`BNT.deficitConst`). Since `σ(Z + Y) < σ(Z) + σ(Y)` for a pair with a density on `ℝ²`, the
triangle inequality for `N_q` is strict; at `q = 1` this is the strict form of the Ball–Nayar–Tkocz
inequality.
-/
import BNT.Deficit.Regular
import BNT.Main

open MeasureTheory Real Set Filter Topology

namespace BNT

variable {F : ℝ × ℝ → ℝ}

namespace DefMain

/-- `s² e^{-c|s|}` is integrable. -/
lemma integrable_sq_mul_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun s : ℝ => s ^ 2 * Real.exp (-c * |s|)) :=
  Dens.integrable_sq_mul_exp_neg_mul_abs hc

/-- For an even log-concave density, `σ(p_t) = √(∫ s² p_t)`. -/
lemma stdDev_lineDensity_eq_sqrt {G : ℝ × ℝ → ℝ} (hG : IsEvenLogConcaveDensity G) (t : ℝ) :
    stdDev (lineDensity G t) = Real.sqrt (∫ s, s ^ 2 * lineDensity G t s) := by
  unfold stdDev
  rw [hG.integral_mul_lineDensity t]
  simp

/-- The standard deviations of the line densities of the approximants converge. -/
lemma tendsto_stdDev_regSeq (hF : IsEvenLogConcaveDensity F) (t : ℝ) :
    Tendsto (fun j : ℕ => stdDev (lineDensity (regSeq F j) t)) atTop
      (𝓝 (stdDev (lineDensity F t))) := by
  obtain ⟨A, c, hc, hdom⟩ := exists_dominating_regSeq hF t
  have hreg := eventually_isRegular_regSeq hF
  have hm : Tendsto (fun j : ℕ => ∫ s, s ^ 2 * lineDensity (regSeq F j) t s) atTop
      (𝓝 (∫ s, s ^ 2 * lineDensity F t s)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => A * (s ^ 2 * Real.exp (-c * |s|))) ?_ ?_
      ((integrable_sq_mul_exp_neg_mul_abs hc).const_mul A) ?_
    · exact hreg.mono fun j hj =>
        ((continuous_pow 2).mul (hj.goodFamily.cont t).1).aestronglyMeasurable
    · refine hdom.mono fun j hj => ae_of_all _ fun s => ?_
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg s) (Approx.lineDensity_regSeq_nonneg hF j t s))]
      calc s ^ 2 * lineDensity (regSeq F j) t s ≤ s ^ 2 * (A * Real.exp (-c * |s|)) :=
            mul_le_mul_of_nonneg_left (hj s) (sq_nonneg s)
        _ = A * (s ^ 2 * Real.exp (-c * |s|)) := by ring
    · exact (ae_tendsto_lineDensity_regSeq hF t).mono fun s hs => hs.const_mul (s ^ 2)
  rw [stdDev_lineDensity_eq_sqrt hF t]
  refine ((Real.continuous_sqrt.tendsto _).comp hm).congr' ?_
  filter_upwards [hreg] with j hj
  exact (stdDev_lineDensity_eq_sqrt hj.isEvenLogConcaveDensity t).symm

/-- Standard deviation is homogeneous: `σ(Z / c) = σ(Z) / c`. -/
lemma stdDev_scale (p : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    stdDev (fun s => c * p (c * s)) = stdDev p / c := by
  unfold stdDev
  have h1 : ∫ s, s * (c * p (c * s)) = c⁻¹ * ∫ u, u * p u := by
    have : ∀ s, s * (c * p (c * s)) = (c * s) * p (c * s) := fun s => by ring
    simp_rw [this]
    rw [Measure.integral_comp_mul_left (fun u => u * p u) c, abs_of_pos (inv_pos.2 hc),
      smul_eq_mul]
  have h2 : ∫ s, s ^ 2 * (c * p (c * s)) = (c ^ 2)⁻¹ * ∫ u, u ^ 2 * p u := by
    have : ∀ s, s ^ 2 * (c * p (c * s)) = (c ^ 2)⁻¹ * c * ((c * s) ^ 2 * p (c * s)) := fun s => by
      field_simp
    simp_rw [this]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun u => u ^ 2 * p u) c,
      abs_of_pos (inv_pos.2 hc), smul_eq_mul]
    field_simp
  rw [h1, h2, show (c ^ 2)⁻¹ * (∫ u, u ^ 2 * p u) - (c⁻¹ * ∫ u, u * p u) ^ 2 =
      c⁻¹ ^ 2 * ((∫ u, u ^ 2 * p u) - (∫ u, u * p u) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hc.le), div_eq_inv_mul]

/-- `N_q(Z / 2) = N_q(Z) / 2` for the density of `Z + Y`. -/
lemma entropyPow_scale_two (hF : IsEvenLogConcaveDensity F) {q : ℝ} :
    entropyPow q (fun s => 2 * lineDensity F 1 (2 * s)) = entropyPow q (lineDensity F 1) / 2 := by
  by_cases hq1 : q = 1
  · subst hq1
    exact entropyPow_scale_one (hF.integrable_lineDensity 1)
      ((hF.lineDensity_isLogConcave 1).integrable_negMulLog (hF.lineDensity_even 1)
        (hF.integrable_lineDensity 1)) (hF.integral_lineDensity 1) two_pos
  · exact entropyPow_scale_of_ne_one hq1 (hF.lineDensity_nonneg 1) two_pos

/-- The pair `(Y, Z)`: its density is `F ∘ swap`. -/
lemma isEvenLogConcaveDensity_swap (hF : IsEvenLogConcaveDensity F) :
    IsEvenLogConcaveDensity (fun x => F x.swap) := by
  refine ⟨?_, ?_, ?_, fun x => ?_⟩
  · have := hF.logConcave.comp_linearMap ((LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ))
    convert this using 1
    funext x
    rfl
  · have h := hF.integrable
    rw [Measure.volume_eq_prod] at h ⊢
    exact h.swap
  · rw [Measure.volume_eq_prod, integral_prod_swap (fun x => F x), ← Measure.volume_eq_prod]
    exact hF.integral_eq_one
  · simpa using hF.even x.swap

/-- The moments of the swapped pair. -/
lemma planarMoment_swap (i j : ℕ) :
    planarMoment (fun x => F x.swap) i j = planarMoment F j i := by
  unfold planarMoment
  have h := integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ × ℝ => x.2 ^ i * x.1 ^ j * F x)
  simp only [Prod.fst_swap, Prod.snd_swap] at h
  rw [Measure.volume_eq_prod, h]
  congr 1
  funext x
  ring

end DefMain

/-- `N_q - c_q σ` is convex along every line of projections. -/
theorem convexOn_entropyPow_sub_stdDev (hF : IsEvenLogConcaveDensity F) {q : ℝ} (hq : 0 < q) :
    ConvexOn ℝ univ
      (fun t => entropyPow q (lineDensity F t) - deficitConst q * stdDev (lineDensity F t)) :=
  ConvexOn.of_tendsto ((eventually_isRegular_regSeq hF).mono fun _ hj =>
      hj.convexOn_entropyPow_sub_stdDev hq)
    fun t => (tendsto_entropyPow_regSeq hF hq t).sub
      ((DefMain.tendsto_stdDev_regSeq hF t).const_mul (deficitConst q))

/-- **The deficit bound** (1.3) for planar pairs. -/
theorem entropyPow_deficit (hF : IsEvenLogConcaveDensity F) {q : ℝ} (hq : 0 < q) :
    deficitConst q * (stdDev (fun z => ∫ y, F (z, y)) + stdDev (fun y => ∫ z, F (z, y)) -
        stdDev (fun s => ∫ y, F (s - y, y))) ≤
      entropyPow q (fun z => ∫ y, F (z, y)) + entropyPow q (fun y => ∫ z, F (z, y)) -
        entropyPow q (fun s => ∫ y, F (s - y, y)) := by
  have hconv := convexOn_entropyPow_sub_stdDev hF.vshear' hq
  have h := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  have e0 : lineDensity (vshear F) 0 = fun z => ∫ y, F (z, y) := funext (lineDensity_vshear_zero F)
  have e1 : lineDensity (vshear F) 1 = fun y => ∫ z, F (z, y) := funext (lineDensity_vshear_one F)
  have eh : lineDensity (vshear F) (1 / 2) = fun s => 2 * lineDensity F 1 (2 * s) :=
    funext lineDensity_vshear_half'
  have eS : lineDensity F 1 = fun s => ∫ y, F (s - y, y) := by
    funext s; simp only [lineDensity, one_mul]
  rw [e0, e1, eh, DefMain.entropyPow_scale_two hF, DefMain.stdDev_scale _ two_pos, eS] at h
  linarith

/-- Standard deviation is strictly subadditive for a pair with a density on `ℝ²`. -/
theorem stdDev_add_lt (hF : IsEvenLogConcaveDensity F) :
    stdDev (fun s => ∫ y, F (s - y, y)) <
      stdDev (fun z => ∫ y, F (z, y)) + stdDev (fun y => ∫ z, F (z, y)) := by
  have eS : (fun s => ∫ y, F (s - y, y)) = lineDensity F 1 := by
    funext s; simp only [lineDensity, one_mul]
  have eZ : (fun z => ∫ y, F (z, y)) = lineDensity F 0 :=
    funext fun z => (lineDensity_zero F z).symm
  have hs := DefMain.isEvenLogConcaveDensity_swap hF
  have eY : (fun y => ∫ z, F (z, y)) = lineDensity (fun x => F x.swap) 0 :=
    funext fun y => by rw [lineDensity_zero]; rfl
  rw [eS, eZ, eY, hF.stdDev_lineDensity, hF.stdDev_lineDensity, hs.stdDev_lineDensity,
    DefMain.planarMoment_swap, DefMain.planarMoment_swap, DefMain.planarMoment_swap]
  have ha := hF.planarMoment_two_zero_pos
  have hd := hF.planarMoment_zero_two_pos
  have hdet := hF.det_pos
  set a := planarMoment F 2 0
  set b := planarMoment F 1 1
  set d := planarMoment F 0 2
  simp only [mul_zero, zero_mul, add_zero, mul_one, one_pow, one_mul, zero_pow two_ne_zero]
  have hsa := Real.sq_sqrt ha.le
  have hsd := Real.sq_sqrt hd.le
  have hb : b < Real.sqrt a * Real.sqrt d := by
    rw [← Real.sqrt_mul ha.le]
    calc b ≤ |b| := le_abs_self b
      _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
      _ < Real.sqrt (a * d) := Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)
  rw [Real.sqrt_lt' (by positivity)]
  nlinarith

/-- The triangle inequality for `N_q` is strict for a pair with a density on `ℝ²`. -/
theorem entropyPow_add_lt (hF : IsEvenLogConcaveDensity F) {q : ℝ} (hq : 0 < q) :
    entropyPow q (fun s => ∫ y, F (s - y, y)) <
      entropyPow q (fun z => ∫ y, F (z, y)) + entropyPow q (fun y => ∫ z, F (z, y)) := by
  have h1 := entropyPow_deficit hF hq
  have h2 := mul_pos (deficitConst_pos hq) (sub_pos.2 (stdDev_add_lt hF))
  linarith

/-- **The Ball–Nayar–Tkocz inequality is strict** for a pair with a density on `ℝ²`. -/
theorem bnt_conjecture_strict (hF : IsEvenLogConcaveDensity F) :
    Real.exp (∫ s, Real.negMulLog (∫ y, F (s - y, y))) <
      Real.exp (∫ z, Real.negMulLog (∫ y, F (z, y))) +
        Real.exp (∫ y, Real.negMulLog (∫ z, F (z, y))) := by
  have h := entropyPow_add_lt hF one_pos
  simpa only [entropyPow, ite_true] using h

end BNT
