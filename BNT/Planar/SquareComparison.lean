/-
# Comparison with the square (Section 8.4, Lemma 8.2)

One-dimensional inequalities for a normalized half-chord function `ℓ` on `[0, R]`: concave,
nonincreasing, `ℓ(0) = 1`, `ℓ(R) = 0`, `∫₀^R ℓ = 1`. In these coordinates
`N_q(Z)/2 = (∫₀^R ℓ^q)^{1/(1-q)}` and `3 Var Z = 3 ∫₀^R r² ℓ(r) dr`.

* `3 Var Z ≥ 1` (by the bathtub bound; the paper uses Jensen), and `N_q(Z)/2 ≥ 1`.
* **Lemma 8.2**: for `0 < q < 1` and `A_q = ∫₀^R ℓ^q`, `t = (A_q - 1)/λ_q` lies in `[0, 1]` and
  `Var (U + t V) = (1 + t²)/3 ≤ Var Z` (`square_comparison`). By (7.1) this `t` is the one for
  which the projection `U + t V` of the square has the same entropy as `Z`
  (`square_pow_eq_chordPow`).
* Consequently the right side of (8.6) is at least `min Γ_q = planarConst q`.

The proofs are in `BNT/Planar/SquareComparison/`: `Basic` (the bounds `0 ≤ ℓ ≤ 1`, `3 Var Z ≥ 1`,
`A_q ≥ 1`), `Superlevel` (the superlevel length `ζ`, its concavity and the layer-cake identity),
`Crossing` (the inequalities for concave `ζ` on `[0, 1]`) and `Lemma` (the identities (8.5) and
their combination). The half-chord function need not be piecewise affine here. Accordingly, in
place of the integration by parts on the affine pieces of `ζ`, the inequality `∫₀¹ Φ'' χ ≥ 0` is
obtained from the sign pattern `-, +, -` of `Φ''` on `(0, 1)` and the vanishing of its integral
and first moment, by comparing `ζ` with its chord through the two sign changes.
-/
import BNT.Square.Gamma
import BNT.Planar.SquareComparison.Lemma

open MeasureTheory Real Set

namespace BNT

/-- `N_q(Z)/2` in normalized chord coordinates. -/
noncomputable def chordPow (q R : ℝ) (ℓ : ℝ → ℝ) : ℝ :=
  if q = 1 then Real.exp (-∫ r in (0 : ℝ)..R, ℓ r * Real.log (ℓ r))
  else (∫ r in (0 : ℝ)..R, ℓ r ^ q) ^ (1 - q)⁻¹

section

variable {R : ℝ} {ℓ : ℝ → ℝ}

/-- `3 Var Z ≥ 1`. -/
theorem one_le_three_mul_chordVariance (hR : 0 < R) (hconc : ConcaveOn ℝ (Icc 0 R) ℓ)
    (hanti : AntitoneOn ℓ (Icc 0 R)) (h0 : ℓ 0 = 1) (hR0 : ℓ R = 0)
    (hint : ∫ r in (0 : ℝ)..R, ℓ r = 1) :
    1 ≤ 3 * ∫ r in (0 : ℝ)..R, r ^ 2 * ℓ r := by
  -- concavity is not needed for the bathtub bound
  have _ := hconc
  exact SquareComparison.one_le_three_mul_variance hR hanti h0 hR0 hint

/-- `N_q(Z)/2 ≥ 1`, since the density is at most `1/2`. -/
theorem one_le_chordPow {q : ℝ} (hq : 0 < q) (hR : 0 < R) (hconc : ConcaveOn ℝ (Icc 0 R) ℓ)
    (hanti : AntitoneOn ℓ (Icc 0 R)) (h0 : ℓ 0 = 1) (hR0 : ℓ R = 0)
    (hint : ∫ r in (0 : ℝ)..R, ℓ r = 1) : 1 ≤ chordPow q R ℓ := by
  unfold chordPow
  split_ifs with h1
  · rw [Real.one_le_exp_iff, neg_nonneg]
    have h := intervalIntegral.integral_nonneg hR.le (f := fun r => -(ℓ r * Real.log (ℓ r)))
      (μ := volume) (fun r hr => neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos
        (SquareComparison.chord_nonneg hR hanti hR0 hr)
        (Real.log_nonpos (SquareComparison.chord_nonneg hR hanti hR0 hr)
          (SquareComparison.chord_le_one hR hanti h0 hr))))
    rw [intervalIntegral.integral_neg] at h
    linarith
  · rcases lt_or_gt_of_ne h1 with hq1 | hq1
    · exact Real.one_le_rpow
        (SquareComparison.one_le_integral_rpow hq.le hq1.le hR hanti h0 hR0 hint)
        (inv_nonneg.2 (by linarith))
    · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (SquareComparison.integral_rpow_pos hq.le hR hconc hanti h0 hR0)
        (SquareComparison.integral_rpow_le_one hq1.le hR hanti h0 hR0 hint)
        (inv_nonpos.2 (by linarith))

/-- **Lemma 8.2.** For `0 < q < 1` and `A_q = ∫₀^R ℓ^q`: `1 ≤ A_q ≤ 2/(1+q) = 1 + λ_q`, and with
`t = (A_q - 1)/λ_q ∈ [0, 1]`, `1 + t² ≤ 3 Var Z`. -/
theorem square_comparison {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (hR : 0 < R)
    (hconc : ConcaveOn ℝ (Icc 0 R) ℓ) (hanti : AntitoneOn ℓ (Icc 0 R)) (h0 : ℓ 0 = 1)
    (hR0 : ℓ R = 0) (hint : ∫ r in (0 : ℝ)..R, ℓ r = 1) :
    1 ≤ ∫ r in (0 : ℝ)..R, ℓ r ^ q ∧ ∫ r in (0 : ℝ)..R, ℓ r ^ q ≤ 2 / (1 + q) ∧
      1 + (((∫ r in (0 : ℝ)..R, ℓ r ^ q) - 1) / Square.lam q) ^ 2 ≤
        3 * ∫ r in (0 : ℝ)..R, r ^ 2 * ℓ r := by
  have hA1 := SquareComparison.one_le_integral_rpow hq.le hq1.le hR hanti h0 hR0 hint
  -- replace `ℓ` by a function which is nonincreasing (hence measurable) on the whole line
  set ℓ' : ℝ → ℝ := fun r => ℓ (max 0 (min r R)) with hℓ'
  have hmem : ∀ r, max 0 (min r R) ∈ Icc 0 R := fun r =>
    ⟨le_max_left _ _, max_le hR.le (min_le_right _ _)⟩
  have heq : EqOn ℓ ℓ' (Icc 0 R) := fun r hr => by
    simp only [hℓ']
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have hanti' : Antitone ℓ' := fun a b hab =>
    hanti (hmem a) (hmem b) (max_le_max le_rfl (min_le_min hab le_rfl))
  have huIcc : uIcc 0 R = Icc 0 R := uIcc_of_le hR.le
  have e1 : ∫ r in (0 : ℝ)..R, ℓ' r = ∫ r in (0 : ℝ)..R, ℓ r :=
    intervalIntegral.integral_congr (fun r hr => (heq (huIcc ▸ hr)).symm)
  have e2 : ∫ r in (0 : ℝ)..R, ℓ' r ^ q = ∫ r in (0 : ℝ)..R, ℓ r ^ q :=
    intervalIntegral.integral_congr (fun r hr => by rw [heq (huIcc ▸ hr)])
  have e3 : ∫ r in (0 : ℝ)..R, r ^ 2 * ℓ' r = ∫ r in (0 : ℝ)..R, r ^ 2 * ℓ r :=
    intervalIntegral.integral_congr (fun r hr => by rw [heq (huIcc ▸ hr)])
  have h := SquareComparison.square_comparison_of_measurable hq hq1 hR hanti'.measurable
    (hconc.congr heq) (hanti'.antitoneOn _) ((heq (left_mem_Icc.2 hR.le)).symm.trans h0)
    ((heq (right_mem_Icc.2 hR.le)).symm.trans hR0) (e1.trans hint)
  rw [e2, e3] at h
  exact ⟨hA1, h.1, h.2⟩

/-- **Lemma 8.2**, the entropy identity: for `0 < q < 1` and `t = (A_q - 1)/λ_q`, the projection
`U + t V` of the square has the same entropy as `Z`. Indeed `N_q(U + t V)/2 = Square.pow q t` by
(7.1) (`Square.entropyPow_lineDensity`), and `Square.pow q t = (∫₀^R ℓ^q)^{1/(1-q)} = N_q(Z)/2`. -/
theorem square_pow_eq_chordPow {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (R : ℝ) (ℓ : ℝ → ℝ) :
    Square.pow q (((∫ r in (0 : ℝ)..R, ℓ r ^ q) - 1) / Square.lam q) = chordPow q R ℓ := by
  have hlam : 0 < Square.lam q := div_pos (by linarith) (by linarith)
  have hq1' : q ≠ 1 := hq1.ne
  simp only [Square.pow, chordPow, hq1', ↓reduceIte]
  rw [mul_div_cancel₀ _ hlam.ne', add_sub_cancel]

/-- The right side of (8.6) is at least `min_{0 ≤ t ≤ 1} Γ_q(t)`. -/
theorem planarConst_le_chord {q : ℝ} (hq : 0 < q) (hR : 0 < R)
    (hconc : ConcaveOn ℝ (Icc 0 R) ℓ) (hanti : AntitoneOn ℓ (Icc 0 R)) (h0 : ℓ 0 = 1)
    (hR0 : ℓ R = 0) (hint : ∫ r in (0 : ℝ)..R, ℓ r = 1) :
    planarConst q ≤ 2 * √3 * q / (1 + q) ^ 2 *
      (3 * ∫ r in (0 : ℝ)..R, r ^ 2 * ℓ r) ^ (3 / 2 : ℝ) * chordPow q R ℓ ^ (2 * q - 1) := by
  have hV := one_le_three_mul_chordVariance hR hconc hanti h0 hR0 hint
  have hn := one_le_chordPow hq hR hconc hanti h0 hR0 hint
  have hK : 0 ≤ 2 * √3 * q / (1 + q) ^ 2 := by positivity
  rcases le_or_gt (1 / 2) q with hq2 | hq2
  · rw [planarConst_of_half_le hq2]
    have h1 : 1 ≤ (3 * ∫ r in (0 : ℝ)..R, r ^ 2 * ℓ r) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow hV (by norm_num)
    have h2 : 1 ≤ chordPow q R ℓ ^ (2 * q - 1) := Real.one_le_rpow hn (by linarith)
    calc 2 * √3 * q / (1 + q) ^ 2 = 2 * √3 * q / (1 + q) ^ 2 * 1 * 1 := by ring
      _ ≤ 2 * √3 * q / (1 + q) ^ 2 * (3 * ∫ r in (0 : ℝ)..R, r ^ 2 * ℓ r) ^ (3 / 2 : ℝ) *
          chordPow q R ℓ ^ (2 * q - 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hK) h2 zero_le_one
          (mul_nonneg hK (zero_le_one.trans h1))
  · have hq1 : q < 1 := by linarith
    obtain ⟨hA1, hA2, hVt⟩ := square_comparison hq hq1 hR hconc hanti h0 hR0 hint
    have hlam : 0 < Square.lam q := div_pos (by linarith) (by linarith)
    have ht0 : 0 ≤ ((∫ r in (0 : ℝ)..R, ℓ r ^ q) - 1) / Square.lam q :=
      div_nonneg (by linarith) hlam.le
    have ht1 : ((∫ r in (0 : ℝ)..R, ℓ r ^ q) - 1) / Square.lam q ≤ 1 := by
      rw [div_le_one hlam, Square.lam]
      have : (2 : ℝ) / (1 + q) = 1 + (1 - q) / (1 + q) := by
        field_simp
        ring
      linarith
    have hpow : Square.pow q (((∫ r in (0 : ℝ)..R, ℓ r ^ q) - 1) / Square.lam q) =
        chordPow q R ℓ := by
      rw [Square.pow, chordPow, ite_eq_right hq1.ne, ite_eq_right hq1.ne,
        mul_div_cancel₀ _ hlam.ne', add_sub_cancel]
    refine (planarConst_le_gamma hq ⟨ht0, ht1⟩).trans ?_
    rw [Square.gamma, hpow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hVt (by norm_num)) hK)
      (Real.rpow_nonneg (zero_le_one.trans hn) _)

end

end BNT
