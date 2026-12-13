/-
# Even log-concave probability densities on the line

Facts about the density `p` of a one-dimensional projection `⟪v, X⟫` used in the reduction of
Theorem 1.1 to the plane: positivity of `p(0)`, the bounds `N_q(p) ≥ 1/p(0) ≥ σ(p)`, finiteness
of `‖p‖_∞`, the scaling rules for the density of `c ⟪v, X⟫`, and invariance of `N_q`, `N_∞` and `σ`
under almost everywhere equality.
-/
import BNT.Deficit.DensityBounds
import BNT.Deficit.Defs
import BNT.Scaling

open MeasureTheory Real Set
open scoped ENNReal

namespace BNT.HigherDim

/-- A measurable, even, log-concave probability density on `ℝ`. -/
structure IsEvenDensity (p : ℝ → ℝ) : Prop where
  measurable : Measurable p
  logConcave : IsLogConcave p
  integrable : Integrable p
  integral_eq_one : ∫ x, p x = 1
  even : ∀ x, p (-x) = p x

/-- A crude bound on the deficit constant: `c_q ≤ 1`. -/
lemma deficitConst_le_one {q : ℝ} (hq : 0 < q) : deficitConst q ≤ 1 := by
  unfold deficitConst
  have h12 : (1 : ℝ) ≤ (12 : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hπ : 3 < π := Real.pi_gt_three
  have hexp : Real.exp (-(3 * (q + 3) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hden : 0 < 3 * π ^ 2 * (12 : ℝ) ^ (3 / 2 : ℝ) * (q + 3) ^ 2 := by positivity
  rw [div_le_one hden]
  have hq3 : 12 * q ≤ (q + 3) ^ 2 := by nlinarith [sq_nonneg (q - 3)]
  have hπ2 : 9 ≤ π ^ 2 := by nlinarith
  calc 16 * q * Real.exp (-(3 * (q + 3) / 2)) ≤ 16 * q * 1 := by gcongr
    _ ≤ 3 * 9 * 1 * (12 * q) := by nlinarith
    _ ≤ 3 * π ^ 2 * (12 : ℝ) ^ (3 / 2 : ℝ) * (q + 3) ^ 2 := by gcongr

/-! ### Invariance under almost everywhere equality -/

lemma entropyPow_congr_ae {q : ℝ} {p p' : ℝ → ℝ} (h : p =ᵐ[volume] p') :
    entropyPow q p = entropyPow q p' := by
  unfold entropyPow
  split_ifs
  · congr 1
    exact integral_congr_ae (h.mono fun s hs => by simp only [hs])
  · congr 1
    exact integral_congr_ae (h.mono fun s hs => by simp only [hs])

lemma entropyPowTop_congr_ae {p p' : ℝ → ℝ} (h : p =ᵐ[volume] p') :
    entropyPowTop p = entropyPowTop p' := by
  unfold entropyPowTop
  rw [eLpNorm_congr_ae h]

lemma stdDev_congr_ae {p p' : ℝ → ℝ} (h : p =ᵐ[volume] p') : stdDev p = stdDev p' := by
  unfold stdDev
  have h1 : ∫ z, z ^ 2 * p z = ∫ z, z ^ 2 * p' z :=
    integral_congr_ae (h.mono fun s hs => by simp only [hs])
  have h2 : ∫ z, z * p z = ∫ z, z * p' z :=
    integral_congr_ae (h.mono fun s hs => by simp only [hs])
  rw [h1, h2]

lemma entropyPow_nonneg {q : ℝ} {p : ℝ → ℝ} (hp : ∀ z, 0 ≤ p z) : 0 ≤ entropyPow q p := by
  unfold entropyPow
  split_ifs
  · exact (Real.exp_pos _).le
  · exact Real.rpow_nonneg (integral_nonneg fun z => Real.rpow_nonneg (hp z) q) _

lemma entropyPowTop_nonneg (p : ℝ → ℝ) : 0 ≤ entropyPowTop p :=
  inv_nonneg.2 ENNReal.toReal_nonneg

/-! ### Scaling -/

/-- The image of a measure with density under a measurable equivalence. -/
lemma map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    (e : α ≃ᵐ β) (g : α → ℝ≥0∞) :
    (μ.withDensity g).map e = (μ.map e).withDensity (g ∘ e.symm) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS, e.restrict_map, lintegral_map_equiv]
  simp

/-- If `Z` has density `p`, then `c Z` has density `s ↦ |c|⁻¹ p (c⁻¹ s)`. -/
lemma map_mul_left_withDensity {p : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) :
    (volume.withDensity fun s => ENNReal.ofReal (p s)).map (fun s => c * s) =
      volume.withDensity fun s => ENNReal.ofReal (|c|⁻¹ * p (c⁻¹ * s)) := by
  set e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc).toMeasurableEquiv with he
  have he' : (fun s => c * s) = e := rfl
  rw [he', map_withDensity_equiv, ← he', Real.map_volume_mul_left hc, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext s
  simp only [he, Pi.smul_apply, Function.comp_apply, Homeomorph.toMeasurableEquiv_symm_coe,
    Homeomorph.mulLeft₀_symm_apply, smul_eq_mul]
  rw [ENNReal.ofReal_mul (inv_nonneg.2 (abs_nonneg c)), abs_inv]

lemma eLpNorm_top_scale {p : ℝ → ℝ} (hp : Measurable p) {c : ℝ} (hc : c ≠ 0) :
    eLpNorm (fun s => |c|⁻¹ * p (c⁻¹ * s)) ⊤ volume = ‖|c|⁻¹‖ₑ * eLpNorm p ⊤ volume := by
  have h1 : (fun s => |c|⁻¹ * p (c⁻¹ * s)) = |c|⁻¹ • (p ∘ fun s => c⁻¹ * s) := by
    funext s; simp [smul_eq_mul]
  rw [h1, eLpNorm_const_smul, ← eLpNorm_map_measure hp.aestronglyMeasurable
    (measurable_const_mul _).aemeasurable, Real.map_volume_mul_left (inv_ne_zero hc),
    eLpNorm_smul_measure_of_ne_zero]
  · simp
  · simp [hc]

namespace IsEvenDensity

variable {p : ℝ → ℝ} (hp : IsEvenDensity p)
include hp

lemma nonneg (z : ℝ) : 0 ≤ p z := hp.logConcave.nonneg z

lemma le_zero (z : ℝ) : p z ≤ p 0 := hp.logConcave.le_zero_of_even hp.even z

lemma pos_zero : 0 < p 0 := by
  by_contra h
  have h0 : ∀ z, p z = 0 := fun z => le_antisymm ((hp.le_zero z).trans (not_lt.1 h)) (hp.nonneg z)
  have := hp.integral_eq_one
  simp [h0] at this

lemma inv_le_entropyPow {q : ℝ} (hq : 0 < q) : (p 0)⁻¹ ≤ entropyPow q p :=
  BNT.inv_le_entropyPow hq hp.pos_zero hp.nonneg hp.le_zero hp.integrable hp.integral_eq_one
    (hp.logConcave.integrable_rpow hp.even hp.integrable hq)
    (hp.logConcave.integrable_negMulLog hp.even hp.integrable)

lemma entropyPow_pos {q : ℝ} (hq : 0 < q) : 0 < entropyPow q p := by
  unfold entropyPow
  split_ifs with hq1
  · exact Real.exp_pos _
  · refine Real.rpow_pos_of_pos ?_ _
    have hsupp : 0 < volume (Function.support p) := by
      have h := hp.integral_eq_one
      rw [← (integral_pos_iff_support_of_nonneg hp.nonneg hp.integrable)]
      rw [h]
      exact one_pos
    rw [integral_pos_iff_support_of_nonneg (fun z => Real.rpow_nonneg (hp.nonneg z) q)
      (hp.logConcave.integrable_rpow hp.even hp.integrable hq)]
    convert hsupp using 2
    ext z
    simp only [Function.mem_support, ne_eq, Real.rpow_eq_zero_iff_of_nonneg (hp.nonneg z),
      hq.ne', not_false_eq_true, and_true]

lemma integral_mul_eq_zero : ∫ z, z * p z = 0 := by
  have h := integral_neg_eq_self (fun z => z * p z) volume
  simp only [hp.even, neg_mul, integral_neg] at h
  linarith

lemma stdDev_le : stdDev p ≤ (p 0)⁻¹ := by
  have h0 := hp.pos_zero
  have h := sq_mul_moment_le hp.logConcave hp.even hp.integrable hp.integral_eq_one
  unfold stdDev
  rw [hp.integral_mul_eq_zero,
    show (p 0)⁻¹ = √((p 0)⁻¹ ^ 2) from (Real.sqrt_sq (inv_nonneg.2 h0.le)).symm]
  apply Real.sqrt_le_sqrt
  have hsq : (0 : ℝ) < p 0 ^ 2 := by positivity
  rw [zero_pow two_ne_zero, sub_zero, inv_pow, ← one_div, le_div_iff₀ hsq]
  linarith

/-- `N_q (c Z) = |c| N_q (Z)`. -/
lemma entropyPow_scale {q : ℝ} (hq : 0 < q) {c : ℝ} (hc : c ≠ 0) :
    entropyPow q (fun s => |c|⁻¹ * p (c⁻¹ * s)) = |c| * entropyPow q p := by
  have hd : 0 < |c|⁻¹ := inv_pos.2 (abs_pos.2 hc)
  have e : (fun s => |c|⁻¹ * p (c⁻¹ * s)) = fun s => |c|⁻¹ * p (|c|⁻¹ * s) := by
    funext s
    rcases lt_or_gt_of_ne hc with h | h
    · rw [abs_of_neg h, inv_neg]
      congr 1
      rw [neg_mul, hp.even]
    · rw [abs_of_pos h]
  rw [e]
  by_cases hq1 : q = 1
  · subst hq1
    rw [entropyPow_scale_one hp.integrable
      (hp.logConcave.integrable_negMulLog hp.even hp.integrable) hp.integral_eq_one hd]
    field_simp
  · rw [entropyPow_scale_of_ne_one hq1 hp.nonneg hd]
    field_simp

/-- `N_∞ (c Z) = |c| N_∞ (Z)`. -/
lemma entropyPowTop_scale {c : ℝ} (hc : c ≠ 0) :
    entropyPowTop (fun s => |c|⁻¹ * p (c⁻¹ * s)) = |c| * entropyPowTop p := by
  unfold entropyPowTop
  rw [eLpNorm_top_scale hp.measurable hc, ENNReal.toReal_mul, mul_inv]
  simp [abs_abs]

lemma eLpNorm_top_lt_top : eLpNorm p ⊤ volume < ⊤ := by
  rw [eLpNorm_exponent_top hp.measurable.aestronglyMeasurable]
  exact eLpNormEssSup_lt_top_of_ae_bound (C := p 0) (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg z)]; exact hp.le_zero z)

lemma eLpNorm_top_ne_zero : eLpNorm p ⊤ volume ≠ 0 := by
  rw [Ne, eLpNorm_eq_zero_iff (by simp)]
  intro h
  have := hp.integral_eq_one
  rw [integral_congr_ae h] at this
  simp at this

lemma entropyPowTop_pos : 0 < entropyPowTop p := by
  unfold entropyPowTop
  exact inv_pos.2 (ENNReal.toReal_pos hp.eLpNorm_top_ne_zero hp.eLpNorm_top_lt_top.ne)

/-- The rescaled density `s ↦ |c|⁻¹ p (c⁻¹ s)` is measurable. -/
lemma measurable_scale (c : ℝ) : Measurable fun s => |c|⁻¹ * p (c⁻¹ * s) :=
  measurable_const.mul (hp.measurable.comp (measurable_const_mul _))

end IsEvenDensity

end BNT.HigherDim
