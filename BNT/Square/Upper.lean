/-
# The square (Section 7.1): the upper bound for the deficit constant

If `N_q - c σ` is convex along the line `U + t V` for the uniform law on `[-1, 1]²`, then
`c ≤ Γ_q(t)` for every `0 ≤ t ≤ 1`, since both functions are twice differentiable on `(0, 1)` with
ratio of second derivatives `Γ_q(t)`. Hence every deficit constant for the square is at most
`min Γ_q = planarConst q`.

At `q = ∞` the entropy exponential `N_∞(U + t V) = 2` is constant on `[0, 1]` while `σ` is strictly
convex, so no positive constant is possible at the endpoint order.
-/
import BNT.Square.Density
import BNT.Square.Gamma

open MeasureTheory Real Set
open scoped InnerProductSpace

namespace BNT

namespace Square

/-! ### Second derivatives -/

namespace Upper

/-- A convex function has nonnegative second derivative wherever it is twice differentiable. -/
lemma second_deriv_nonneg_of_convexOn {φ φ' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) {φ'' t : ℝ}
    (hconv : ConvexOn ℝ s φ) (h1 : ∀ x ∈ s, HasDerivAt φ (φ' x) x) (h2 : HasDerivAt φ' φ'' t)
    (ht : t ∈ s) : 0 ≤ φ'' := by
  have hmono : MonotoneOn φ' s := by
    intro x hx y hy hxy
    have := hconv.monotoneOn_deriv (fun x hx => (h1 x hx).differentiableAt) hx hy hxy
    rwa [(h1 x hx).deriv, (h1 y hy).deriv] at this
  exact (h2.hasDerivWithinAt (s := s)).nonneg_of_monotoneOn (hs.preperfect t ht) hmono

/-- `N_q^□/2 > 0` on `[0, 1]`. -/
lemma pow_pos {q : ℝ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < pow q t := by
  rw [pow]
  split_ifs
  · exact Real.exp_pos _
  · exact Real.rpow_pos_of_pos (Trapezoid.one_add_lam_mul_pos hq ht) _

/-- `N_q^□/2` solves `P' = P^q / (1 + q)` on `[0, 1]`. -/
lemma hasDerivAt_pow {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (pow q) (pow q x ^ q / (1 + q)) x := by
  by_cases hq1 : q = 1
  · subst hq1
    have hfun : pow 1 = fun t : ℝ => Real.exp (t / 2) := by
      funext t
      rw [pow, ite_eq_left rfl]
    have h := ((hasDerivAt_id' x).div_const 2).exp
    rw [hfun]
    convert h using 1
    rw [Real.rpow_one]
    ring
  · have h1q : 0 < 1 + q := by linarith
    have h1q' : 1 - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq1)
    have hpos := Trapezoid.one_add_lam_mul_pos hq hx
    have hfun : pow q = fun t : ℝ => (1 + lam q * t) ^ (1 - q)⁻¹ := by
      funext t
      rw [pow, ite_eq_right hq1]
    have h := (((hasDerivAt_id' x).const_mul (lam q)).const_add 1).rpow_const (p := (1 - q)⁻¹)
      (Or.inl hpos.ne')
    rw [hfun]
    convert h using 1
    dsimp only
    rw [← Real.rpow_mul hpos.le, show (1 - q)⁻¹ * q = (1 - q)⁻¹ - 1 by field_simp; ring, lam]
    field_simp

/-- `(N_q^□/2)'' = q / (1 + q)² · (N_q^□/2)^{2q-1}` on `[0, 1]`. -/
lemma hasDerivAt_pow_rpow {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => pow q t ^ q / (1 + q)) (q / (1 + q) ^ 2 * pow q x ^ (2 * q - 1)) x := by
  have h1q : 0 < 1 + q := by linarith
  have hP := pow_pos hq hx
  have h := ((hasDerivAt_pow hq hx).rpow_const (p := q) (Or.inl hP.ne')).div_const (1 + q)
  convert h using 1
  rw [show 2 * q - 1 = q + (q - 1) by ring, Real.rpow_add hP]
  field_simp

/-- `σ'(t) = t / (3 σ(t))` for `σ(t) = √((1 + t²)/3)`. -/
lemma hasDerivAt_sigma (x : ℝ) :
    HasDerivAt (fun t : ℝ => √((1 + t ^ 2) / 3)) (x / (3 * √((1 + x ^ 2) / 3))) x := by
  have hpos : (0 : ℝ) < (1 + x ^ 2) / 3 := by positivity
  have h := ((((_root_.hasDerivAt_pow 2 x).const_add 1).div_const 3).sqrt hpos.ne')
  convert h using 1
  have := Real.sqrt_pos.2 hpos
  push_cast
  field_simp

/-- `σ''(t) = 1 / (9 σ(t)³)` for `σ(t) = √((1 + t²)/3)`. -/
lemma hasDerivAt_sigma' (x : ℝ) :
    HasDerivAt (fun t : ℝ => t / (3 * √((1 + t ^ 2) / 3)))
      (1 / (9 * √((1 + x ^ 2) / 3) ^ 3)) x := by
  have hpos : (0 : ℝ) < (1 + x ^ 2) / 3 := by positivity
  have hσ := Real.sqrt_pos.2 hpos
  have hsq : √((1 + x ^ 2) / 3) ^ 2 = (1 + x ^ 2) / 3 := Real.sq_sqrt hpos.le
  have h := (hasDerivAt_id' x).div ((hasDerivAt_sigma x).const_mul 3) (by positivity)
  convert h using 1
  field_simp
  linear_combination (-27) * hsq

/-- `(1 + t²)^{3/2} = 3√3 σ(t)³` for `σ(t) = √((1 + t²)/3)`. -/
lemma rpow_three_halves_eq (x : ℝ) :
    (1 + x ^ 2) ^ (3 / 2 : ℝ) = 3 * √3 * √((1 + x ^ 2) / 3) ^ 3 := by
  have hpos : (0 : ℝ) < (1 + x ^ 2) / 3 := by positivity
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have e1 : (1 + x ^ 2 : ℝ) = (√3 * √((1 + x ^ 2) / 3)) ^ 2 := by
    rw [mul_pow, h3, Real.sq_sqrt hpos.le]
    ring
  have e2 : (1 + x ^ 2 : ℝ) ^ (3 / 2 : ℝ) = (√3 * √((1 + x ^ 2) / 3)) ^ 3 := by
    conv_lhs => rw [e1]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e2, mul_pow]
  linear_combination (√3 * √((1 + x ^ 2) / 3) ^ 3) * h3

end Upper

/-! ### The upper bound -/

/-- If `N_q - c σ` is convex along the line `U + t V`, then `c ≤ Γ_q(t)` on `[0, 1]`. -/
theorem le_gamma_of_lineConvex {q c : ℝ} (hq : 0 < q)
    (h : LineConvex q c (uniformDensity squareBody)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    c ≤ gamma q t := by
  have hint : ∀ x ∈ Ioo (0 : ℝ) 1, c ≤ gamma q x := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hconv : ConvexOn ℝ (Ioo (0 : ℝ) 1) fun t => 2 * pow q t - c * √((1 + t ^ 2) / 3) := by
      refine (h.subset (subset_univ _) (convex_Ioo _ _)).congr fun y hy => ?_
      dsimp only
      rw [entropyPow_lineDensity hq (Ioo_subset_Icc_self hy), stdDev_lineDensity]
    have h1 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => 2 * pow q t - c * √((1 + t ^ 2) / 3))
        (2 * (pow q y ^ q / (1 + q)) - c * (y / (3 * √((1 + y ^ 2) / 3)))) y := fun y hy =>
      ((Upper.hasDerivAt_pow hq (Ioo_subset_Icc_self hy)).const_mul 2).sub
        ((Upper.hasDerivAt_sigma y).const_mul c)
    have h2 : HasDerivAt
        (fun y => 2 * (pow q y ^ q / (1 + q)) - c * (y / (3 * √((1 + y ^ 2) / 3))))
        (2 * (q / (1 + q) ^ 2 * pow q x ^ (2 * q - 1)) -
          c * (1 / (9 * √((1 + x ^ 2) / 3) ^ 3))) x :=
      ((Upper.hasDerivAt_pow_rpow hq hxI).const_mul 2).sub ((Upper.hasDerivAt_sigma' x).const_mul c)
    have h0 := Upper.second_deriv_nonneg_of_convexOn isOpen_Ioo hconv h1 h2 hx
    have hσ : 0 < √((1 + x ^ 2) / 3) := Real.sqrt_pos.2 (by positivity)
    have h9 : 0 < 9 * √((1 + x ^ 2) / 3) ^ 3 := by positivity
    have key : c ≤ 18 * √((1 + x ^ 2) / 3) ^ 3 * (q / (1 + q) ^ 2 * pow q x ^ (2 * q - 1)) := by
      have := mul_le_mul_of_nonneg_right (sub_nonneg.1 h0) h9.le
      rw [mul_assoc, one_div, inv_mul_cancel₀ h9.ne', mul_one] at this
      linarith
    have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
    refine key.trans_eq ?_
    rw [gamma, Upper.rpow_three_halves_eq]
    linear_combination
      (-(6 * √((1 + x ^ 2) / 3) ^ 3 * q / (1 + q) ^ 2 * pow q x ^ (2 * q - 1))) * h3
  have hcl : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo (by norm_num)
  exact le_on_closure hint continuousOn_const (hcl ▸ continuousOn_gamma hq) (hcl ▸ ht)

theorem le_planarConst_of_lineConvex {q c : ℝ} (hq : 0 < q)
    (h : LineConvex q c (uniformDensity squareBody)) : c ≤ planarConst q :=
  le_gamma_of_lineConvex hq h (tq_mem_Icc hq)

/-- **The square bounds the deficit constant**: every deficit constant for the uniform law on
`[-1, 1]²` is at most `min_{0 ≤ t ≤ 1} Γ_q(t)`. -/
theorem le_planarConst {q c : ℝ} (hq : 0 < q)
    (h : IsDeficitConstFor q c (uniformDensity squareBodyE)) : c ≤ planarConst q := by
  have hF := isSymmConvexBody_squareBody.isEvenLogConcaveDensity
  have hFm := isSymmConvexBody_squareBody.measurable_uniformDensity
  have hlaw : (lawOf (uniformDensity squareBodyE)).map
      (fun x => (⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫_ℝ,
        ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), x⟫_ℝ)) =
      volume.withDensity fun x => ENNReal.ofReal (uniformDensity squareBody x) := by
    have hE : uniformDensity squareBodyE = ofPlane (uniformDensity squareBody) :=
      uniformDensity_preimage_plane (measurableSet_Icc.prod measurableSet_Icc)
    rw [hE]
    exact lawOf_ofPlane_map hFm hF.logConcave.nonneg
  exact le_planarConst_of_lineConvex hq
    (h.lineConvex isSymmConvexBody_squareBodyE.isEvenLogConcaveDensityOn hq
      linearIndependent_single_fin_two hFm hF hlaw)

/-- At `q = ∞` there is no positive deficit constant: `N_∞ - c σ` is not convex along the line
`U + t V` for any `c > 0`. -/
theorem not_convexOn_entropyPowTop_sub {c : ℝ} (hc : 0 < c) :
    ¬ ConvexOn ℝ univ (fun t => entropyPowTop (lineDensity (uniformDensity squareBody) t) -
      c * stdDev (lineDensity (uniformDensity squareBody) t)) := by
  intro h
  have h2 := h.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
  rw [e] at h2
  simp only [smul_eq_mul] at h2
  rw [entropyPowTop_lineDensity (t := 1 / 2) ⟨by norm_num, by norm_num⟩,
    entropyPowTop_lineDensity (t := 0) ⟨le_rfl, by norm_num⟩,
    entropyPowTop_lineDensity (t := 1) ⟨by norm_num, le_rfl⟩,
    stdDev_lineDensity, stdDev_lineDensity, stdDev_lineDensity] at h2
  have ha2 : √((1 + (0 : ℝ) ^ 2) / 3) ^ 2 = 1 / 3 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hb2 : √((1 + (1 : ℝ) ^ 2) / 3) ^ 2 = 2 / 3 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hm2 : √((1 + (1 / 2 : ℝ) ^ 2) / 3) ^ 2 = 5 / 12 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have ha0 := Real.sqrt_nonneg ((1 + (0 : ℝ) ^ 2) / 3)
  have hb0 := Real.sqrt_nonneg ((1 + (1 : ℝ) ^ 2) / 3)
  have hm0 := Real.sqrt_nonneg ((1 + (1 / 2 : ℝ) ^ 2) / 3)
  generalize √((1 + (0 : ℝ) ^ 2) / 3) = a at h2 ha2 ha0
  generalize √((1 + (1 : ℝ) ^ 2) / 3) = b at h2 hb2 hb0
  generalize √((1 + (1 / 2 : ℝ) ^ 2) / 3) = m at h2 hm2 hm0
  have hab : a + b ≤ 2 * m := by
    by_contra hcon
    have := mul_pos hc (sub_pos.2 (not_le.1 hcon))
    linarith
  have h1 : a * b ≤ 1 / 3 := by
    nlinarith [mul_self_le_mul_self (add_nonneg ha0 hb0) hab]
  have h3 : a * b * (a * b) = 2 / 9 := by
    rw [show a * b * (a * b) = a ^ 2 * b ^ 2 by ring, ha2, hb2]
    norm_num
  nlinarith [mul_self_le_mul_self (mul_nonneg ha0 hb0) h1]

end Square

end BNT
