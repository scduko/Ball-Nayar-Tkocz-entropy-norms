/-
# The best constants (Theorems 1.2 and 8.1)

For `0 < q < ∞` let `C_q` (`BNT.bestConst q`) be the best constant in the deficit bound (1.3)
over all centrally symmetric log-concave laws in every dimension, and `C_{q,n}^unif`
(`BNT.bestConstUnif q n`) the best constant for uniform laws on centrally symmetric convex bodies
in `ℝⁿ`.

* **Theorem 1.2**: `C_q ≍ C_{q,n}^unif ≍ q/(1+q)³` for `n ≥ 3` and `C_{q,2}^unif ≍ q/(1+q)²`,
  uniformly in `q` and `n` (`BNT.optimal_order`); the best constant for the uniform law on
  `[-1,1]²` is `C_{q,2}^unif` (`BNT.isGreatest_square`).
* **Theorem 8.1**: `C_{q,2}^unif = min_{0 ≤ t ≤ 1} Γ_q(t) = Γ_q(t_q)` (`BNT.bestConstUnif_two`),
  which is `2√3 q/(1+q)²` for `q ≥ 1/2`.
-/
import BNT.Sharp.LowerBound
import BNT.Planar.Main
import BNT.ThreeDim

open MeasureTheory Real Set

namespace BNT

/-! ### The best constants are attained -/

/-- Every deficit constant in dimension two is at most `min Γ_q`. -/
theorem IsDeficitConstUnif.le_planarConst {q c : ℝ} (hq : 0 < q) (h : IsDeficitConstUnif q 2 c) :
    c ≤ planarConst q :=
  Square.le_planarConst hq (h _ isSymmConvexBody_squareBodyE)

/-- A family of inequalities `c * D ≤ R` with `D ≥ 0` passes to the supremum of the constants. -/
private lemma sSup_mul_le {S : Set ℝ} (hne : S.Nonempty) {D R : ℝ} (hD : 0 ≤ D)
    (h : ∀ c ∈ S, c * D ≤ R) : sSup S * D ≤ R := by
  rcases hD.eq_or_lt with rfl | hD
  · obtain ⟨c, hc⟩ := hne
    simpa using h c hc
  · rw [← le_div_iff₀ hD]
    exact csSup_le hne fun c hc => (le_div_iff₀ hD).2 (h c hc)

/-- There is a deficit constant: the set defining `C_q` is nonempty. -/
private lemma nonempty_isDeficitConst {q : ℝ} (hq : 0 < q) : {c | IsDeficitConst q c}.Nonempty :=
  ⟨deficitConst q, (isCurvatureConst_deficitConst hq).isDeficitConst hq⟩

private lemma nonempty_isDeficitConstUnif {q : ℝ} (hq : 0 < q) (n : ℕ) :
    {c | IsDeficitConstUnif q n c}.Nonempty := by
  obtain ⟨c, hc⟩ := nonempty_isDeficitConst hq
  exact ⟨c, hc.isDeficitConstUnif n⟩

/-- Deficit constants for uniform laws in dimension `n ≥ 2` are bounded by `min Γ_q`. -/
private lemma bddAbove_isDeficitConstUnif {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 2 ≤ n) :
    BddAbove {c | IsDeficitConstUnif q n c} :=
  ⟨planarConst q, fun _ hc => (hc.of_le hn).le_planarConst hq⟩

private lemma bddAbove_isDeficitConst {q : ℝ} (hq : 0 < q) : BddAbove {c | IsDeficitConst q c} :=
  ⟨planarConst q, fun _ hc => (hc.isDeficitConstUnif 2).le_planarConst hq⟩

/-- `C_q` is the largest constant in the deficit bound (1.3). -/
theorem isGreatest_bestConst {q : ℝ} (hq : 0 < q) :
    IsGreatest {c | IsDeficitConst q c} (bestConst q) := by
  refine ⟨fun n f hf u v => ?_, fun c hc => le_csSup (bddAbove_isDeficitConst hq) hc⟩
  exact sSup_mul_le (nonempty_isDeficitConst hq) (sub_nonneg.2 (hf.stdDevNorm_add_le u v))
    fun c hc => hc n f hf u v

/-- A constant is admissible in the deficit bound exactly when it is at most `C_q`. -/
theorem isDeficitConst_iff_le_bestConst {q c : ℝ} (hq : 0 < q) :
    IsDeficitConst q c ↔ c ≤ bestConst q :=
  ⟨fun h => (isGreatest_bestConst hq).2 h,
    fun h n f hf => ((isGreatest_bestConst hq).1 n f hf).mono hf h⟩

/-- **(5.10)**: the explicit constant `c_q` of Theorem 1.1 is a lower bound for the best constant,
`C_q ≥ c_q`. -/
theorem deficitConst_le_bestConst {q : ℝ} (hq : 0 < q) : deficitConst q ≤ bestConst q :=
  (isDeficitConst_iff_le_bestConst hq).1 ((isCurvatureConst_deficitConst hq).isDeficitConst hq)

/-- `C_{q,n}^unif` is the largest constant in the deficit bound for uniform laws on centrally
symmetric convex bodies in `ℝⁿ`, `n ≥ 2`. -/
theorem isGreatest_bestConstUnif {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {c | IsDeficitConstUnif q n c} (bestConstUnif q n) := by
  refine ⟨fun K hK u v => ?_, fun c hc => le_csSup (bddAbove_isDeficitConstUnif hq hn) hc⟩
  exact sSup_mul_le (nonempty_isDeficitConstUnif hq n)
    (sub_nonneg.2 (hK.isEvenLogConcaveDensityOn.stdDevNorm_add_le u v)) fun c hc => hc K hK u v

/-- A constant is admissible in the deficit bound for uniform laws on centrally symmetric convex
bodies in `ℝⁿ`, `n ≥ 2`, exactly when it is at most `C_{q,n}^unif`. -/
theorem isDeficitConstUnif_iff_le_bestConstUnif {q c : ℝ} (hq : 0 < q) {n : ℕ} (hn : 2 ≤ n) :
    IsDeficitConstUnif q n c ↔ c ≤ bestConstUnif q n :=
  ⟨fun h => (isGreatest_bestConstUnif hq hn).2 h,
    fun h K hK => ((isGreatest_bestConstUnif hq hn).1 K hK).mono hK.isEvenLogConcaveDensityOn h⟩

/-- `C_q ≤ C_{q,n}^unif`. -/
theorem bestConst_le_bestConstUnif {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 2 ≤ n) :
    bestConst q ≤ bestConstUnif q n :=
  (isDeficitConstUnif_iff_le_bestConstUnif hq hn).1
    ((isGreatest_bestConst hq).1.isDeficitConstUnif n)

/-- `C_{q,n}^unif` is nonincreasing in the dimension. -/
theorem bestConstUnif_anti {q : ℝ} (hq : 0 < q) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    bestConstUnif q n ≤ bestConstUnif q m :=
  (isDeficitConstUnif_iff_le_bestConstUnif hq hm).1
    ((isGreatest_bestConstUnif hq (hm.trans hmn)).1.of_le hmn)

/-- `C_q > 0`. -/
theorem bestConst_pos {q : ℝ} (hq : 0 < q) : 0 < bestConst q := by
  obtain ⟨c₁, hc₁, h⟩ := exists_isDeficitConst
  have hpos : 0 < c₁ * (q / (1 + q) ^ 3) := by positivity
  exact hpos.trans_le ((isDeficitConst_iff_le_bestConst hq).1 (h q hq))

/-! ### Theorem 8.1 -/

/-- **Theorem 8.1.** `C_{q,2}^unif = min_{0 ≤ t ≤ 1} Γ_q(t) = Γ_q(t_q)` for every `0 < q < ∞`. -/
theorem bestConstUnif_two {q : ℝ} (hq : 0 < q) : bestConstUnif q 2 = planarConst q :=
  le_antisymm ((isGreatest_bestConstUnif hq le_rfl).1.le_planarConst hq)
    ((isDeficitConstUnif_iff_le_bestConstUnif hq le_rfl).1 (isDeficitConstUnif_two_planarConst hq))

/-- `C_{q,2}^unif = 2√3 q/(1+q)²` for `q ≥ 1/2`. -/
theorem bestConstUnif_two_of_half_le {q : ℝ} (hq : 1 / 2 ≤ q) :
    bestConstUnif q 2 = 2 * √3 * q / (1 + q) ^ 2 := by
  rw [bestConstUnif_two (by linarith), planarConst_of_half_le hq]

/-- `C_{1,2}^unif = √3/2`. -/
theorem bestConstUnif_one_two : bestConstUnif 1 2 = √3 / 2 := by
  rw [bestConstUnif_two one_pos, planarConst_one]

/-- **Theorem 1.2**, last assertion: the best constant for the uniform law on `[-1,1]²` is
`C_{q,2}^unif`. -/
theorem isGreatest_square {q : ℝ} (hq : 0 < q) :
    IsGreatest {c | IsDeficitConstFor q c (uniformDensity squareBodyE)} (bestConstUnif q 2) := by
  rw [bestConstUnif_two hq]
  exact ⟨isDeficitConstUnif_two_planarConst hq _ isSymmConvexBody_squareBodyE,
    fun c hc => Square.le_planarConst hq hc⟩

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2.** There are absolute constants `c₁, c₂ > 0` such that for every `0 < q < ∞`:
`c₁ q/(1+q)³ ≤ C_q ≤ C_{q,n}^unif ≤ c₂ q/(1+q)³` for all `n ≥ 3`, and
`c₁ q/(1+q)² ≤ C_{q,2}^unif ≤ c₂ q/(1+q)²`. -/
theorem optimal_order : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ q : ℝ, 0 < q →
    c₁ * (q / (1 + q) ^ 3) ≤ bestConst q ∧
    (∀ n : ℕ, 3 ≤ n → bestConst q ≤ bestConstUnif q n ∧
      bestConstUnif q n ≤ c₂ * (q / (1 + q) ^ 3)) ∧
    c₁ * (q / (1 + q) ^ 2) ≤ bestConstUnif q 2 ∧ bestConstUnif q 2 ≤ c₂ * (q / (1 + q) ^ 2) := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_isDeficitConst
  obtain ⟨C, hC, h₃⟩ := exists_isDeficitConstUnif_three_le
  have h3 : (0 : ℝ) < √3 := by positivity
  refine ⟨min c₁ √3, max (10 * √3) (C * (5 / 4) ^ 3), lt_min hc₁ h3,
    lt_max_of_lt_left (by positivity), fun q hq => ?_⟩
  have hq1 : 0 < 1 + q := by linarith
  have hr2 : 0 ≤ q / (1 + q) ^ 2 := by positivity
  have hr3 : 0 ≤ q / (1 + q) ^ 3 := by positivity
  have htwo := bestConstUnif_two hq
  obtain ⟨hlo, hhi⟩ := planarConst_bounds hq
  refine ⟨?_, fun n hn => ⟨bestConst_le_bestConstUnif hq (by omega), ?_⟩, ?_, ?_⟩
  · -- `c₁ q/(1+q)³ ≤ C_q`
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hr3).trans
      ((isDeficitConst_iff_le_bestConst hq).1 (h₁ q hq))
  · -- `C_{q,n}^unif ≤ C_{q,3}^unif ≲ q/(1+q)³`
    refine (bestConstUnif_anti hq (by norm_num) hn).trans ?_
    rcases le_total q 4 with hq4 | hq4
    · -- small `q`: the planar bound
      have h32 : bestConstUnif q 3 ≤ planarConst q :=
        htwo ▸ bestConstUnif_anti hq le_rfl (by norm_num)
      have e : 2 * √3 * (q / (1 + q) ^ 2) = 2 * √3 * (1 + q) * (q / (1 + q) ^ 3) := by
        field_simp
      have h10 : 2 * √3 * (1 + q) ≤ 10 * √3 := by nlinarith
      calc bestConstUnif q 3 ≤ 2 * √3 * (q / (1 + q) ^ 2) := h32.trans hhi
        _ = 2 * √3 * (1 + q) * (q / (1 + q) ^ 3) := e
        _ ≤ 10 * √3 * (q / (1 + q) ^ 3) := mul_le_mul_of_nonneg_right h10 hr3
        _ ≤ max (10 * √3) (C * (5 / 4) ^ 3) * (q / (1 + q) ^ 3) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hr3
    · -- large `q`: the three-dimensional example
      have h := h₃ q hq4 _ (isGreatest_bestConstUnif hq (by norm_num : 2 ≤ 3)).1
      have hcube : (1 + q) ^ 3 ≤ (5 / 4) ^ 3 * q ^ 3 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hq1.le (by linarith) 3
      have e : C / q ^ 2 ≤ C * (5 / 4) ^ 3 * (q / (1 + q) ^ 3) := by
        rw [div_le_iff₀ (by positivity)]
        have : C * (5 / 4) ^ 3 * (q / (1 + q) ^ 3) * q ^ 2 =
            C * ((5 / 4) ^ 3 * q ^ 3 / (1 + q) ^ 3) := by
          field_simp
        rw [this]
        exact le_mul_of_one_le_right hC.le ((one_le_div (by positivity)).2 hcube)
      exact h.trans (e.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr3))
  · -- `c₁ q/(1+q)² ≤ C_{q,2}^unif`
    rw [htwo]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hr2).trans hlo
  · -- `C_{q,2}^unif ≤ c₂ q/(1+q)²`
    rw [htwo]
    have h210 : 2 * √3 ≤ max (10 * √3) (C * (5 / 4) ^ 3) :=
      le_trans (by linarith) (le_max_left _ _)
    exact hhi.trans (mul_le_mul_of_nonneg_right h210 hr2)

end BNT
