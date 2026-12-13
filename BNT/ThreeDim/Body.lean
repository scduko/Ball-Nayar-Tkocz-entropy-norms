/-
# The body `K_q` of Section 7.2

For `q > 0` let `δ(z) = |z| / (√q (1 - |z|))` for `|z| < 1`. Since `δ` is even and convex on
`(-1, 1)`, the set `K_q = {(z, y, u) : |z| < 1, |u| + max(|y|, δ(z)) ≤ 1}` is a centrally
symmetric convex body in `ℝ³`. It is closed because the condition `δ(z) ≤ 1 - |u|` can be written
as `|z| ≤ (1 - |u|) √q (1 - |z|)`, which already forces `|z| < 1`.
-/
import BNT.BestConst.Product

open MeasureTheory Real Set

namespace BNT

namespace ThreeDim

/-- `δ(z) = |z| / (√q (1 - |z|))` on `|z| < 1`. -/
noncomputable def delta (q z : ℝ) : ℝ := |z| / (√q * (1 - |z|))

/-- The body `K_q` of Section 7.2. -/
def body (q : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | |x 0| < 1 ∧ |x 2| + max |x 1| (delta q (x 0)) ≤ 1}

lemma delta_neg (q z : ℝ) : delta q (-z) = delta q z := by simp [delta]

lemma delta_abs (q z : ℝ) : delta q |z| = delta q z := by simp [delta]

lemma delta_nonneg (q : ℝ) {z : ℝ} (hz : |z| ≤ 1) : 0 ≤ delta q z :=
  div_nonneg (abs_nonneg z) (mul_nonneg (Real.sqrt_nonneg q) (by linarith))

lemma delta_le_iff {q : ℝ} (hq : 0 < q) {z : ℝ} (hz : |z| < 1) (a : ℝ) :
    delta q z ≤ a ↔ |z| ≤ a * (√q * (1 - |z|)) := by
  unfold delta
  rw [div_le_iff₀ (mul_pos (Real.sqrt_pos.2 hq) (by linarith))]

/-- `δ` is convex on `(-1, 1)`. -/
lemma delta_convex {q : ℝ} (hq : 0 < q) {z z' a b : ℝ} (hz : |z| < 1) (hz' : |z'| < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    delta q (a * z + b * z') ≤ a * delta q z + b * delta q z' := by
  have hsq := Real.sqrt_pos.2 hq
  have hu : 0 < 1 - |z| := by linarith
  have hu' : 0 < 1 - |z'| := by linarith
  have hm : |a * z + b * z'| ≤ a * |z| + b * |z'| := by
    calc |a * z + b * z'| ≤ |a * z| + |b * z'| := abs_add_le _ _
      _ = a * |z| + b * |z'| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hw : 0 < a * (1 - |z|) + b * (1 - |z'|) := by
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this
      simpa using hu'
    · have := mul_pos ha' hu
      have := mul_nonneg hb hu'.le
      linarith
  have hw' : a * (1 - |z|) + b * (1 - |z'|) = 1 - (a * |z| + b * |z'|) := by
    linear_combination hab
  have hm1 : 0 < 1 - |a * z + b * z'| := by linarith
  -- monotonicity in `|z|`
  have h1 : delta q (a * z + b * z') ≤
      (a * |z| + b * |z'|) / (√q * (1 - (a * |z| + b * |z'|))) := by
    unfold delta
    rw [div_le_div_iff₀ (mul_pos hsq hm1) (mul_pos hsq (by linarith))]
    have : |a * z + b * z'| * (1 - (a * |z| + b * |z'|)) ≤
        (a * |z| + b * |z'|) * (1 - |a * z + b * z'|) := by linarith
    calc |a * z + b * z'| * (√q * (1 - (a * |z| + b * |z'|)))
        = √q * (|a * z + b * z'| * (1 - (a * |z| + b * |z'|))) := by ring
      _ ≤ √q * ((a * |z| + b * |z'|) * (1 - |a * z + b * z'|)) :=
          mul_le_mul_of_nonneg_left this hsq.le
      _ = (a * |z| + b * |z'|) * (√q * (1 - |a * z + b * z'|)) := by ring
  -- convexity of `x ↦ 1 / x`
  have h2 : 1 / (a * (1 - |z|) + b * (1 - |z'|)) ≤ a / (1 - |z|) + b / (1 - |z'|) := by
    rw [div_add_div _ _ hu.ne' hu'.ne', div_le_div_iff₀ hw (mul_pos hu hu')]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((1 - |z|) - (1 - |z'|)))]
  refine h1.trans ?_
  have e1 : (a * |z| + b * |z'|) / (√q * (1 - (a * |z| + b * |z'|))) =
      (1 / (a * (1 - |z|) + b * (1 - |z'|)) - 1) / √q := by
    rw [← hw']
    field_simp
    linarith
  have e2 : a * delta q z + b * delta q z' =
      (a / (1 - |z|) + b / (1 - |z'|) - 1) / √q := by
    unfold delta
    field_simp
    linear_combination (-(1 - |z|) * (1 - |z'|)) * hab
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (by linarith) hsq.le

/-- A description of `K_q` by closed conditions. -/
lemma body_eq {q : ℝ} (hq : 0 < q) :
    body q = {x | |x 1| + |x 2| ≤ 1 ∧ |x 0| ≤ (1 - |x 2|) * (√q * (1 - |x 0|))} := by
  have hsq := Real.sqrt_pos.2 hq
  ext x
  simp only [body, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h⟩
    have h1 : |x 1| ≤ 1 - |x 2| := by linarith [le_max_left |x 1| (delta q (x 0))]
    have h2 : delta q (x 0) ≤ 1 - |x 2| := by linarith [le_max_right |x 1| (delta q (x 0))]
    exact ⟨by linarith, (delta_le_iff hq h0 _).1 h2⟩
  · rintro ⟨h1, h2⟩
    have h0 : |x 0| < 1 := by
      by_contra h
      rw [not_lt] at h
      have : (1 - |x 2|) * (√q * (1 - |x 0|)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [abs_nonneg (x 1)])
          (mul_nonpos_of_nonneg_of_nonpos hsq.le (by linarith))
      linarith
    refine ⟨h0, ?_⟩
    have h3 : delta q (x 0) ≤ 1 - |x 2| := (delta_le_iff hq h0 _).2 h2
    have : max |x 1| (delta q (x 0)) ≤ 1 - |x 2| := max_le (by linarith) h3
    linarith

lemma abs_le_one_of_mem_body {q : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ body q)
    (i : Fin 3) : |x i| ≤ 1 := by
  obtain ⟨h0, h⟩ := hx
  have h1 := le_max_left |x 1| (delta q (x 0))
  have h2 := le_max_right |x 1| (delta q (x 0))
  have h3 := delta_nonneg q h0.le
  fin_cases i
  · exact h0.le
  · show |x 1| ≤ 1
    linarith [abs_nonneg (x 2)]
  · show |x 2| ≤ 1
    linarith

lemma abs_combo_le {z z' a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a * z + b * z'| ≤ a * |z| + b * |z'| :=
  calc |a * z + b * z'| ≤ |a * z| + |b * z'| := abs_add_le _ _
    _ = a * |z| + b * |z'| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

lemma abs_combo_lt_one {z z' a b : ℝ} (hz : |z| < 1) (hz' : |z'| < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : |a * z + b * z'| < 1 := by
  refine (abs_combo_le ha hb).trans_lt ?_
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this
    simpa using hz'
  · have := mul_lt_mul_of_pos_left hz ha'
    have := mul_le_mul_of_nonneg_left hz'.le hb
    linarith

/-- `(z, y) ↦ max(|y|, δ(z))` is convex on `|z| < 1`. -/
lemma max_abs_delta_convex {q : ℝ} (hq : 0 < q) {z z' y y' a b : ℝ} (hz : |z| < 1)
    (hz' : |z'| < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    max |a * y + b * y'| (delta q (a * z + b * z')) ≤
      a * max |y| (delta q z) + b * max |y'| (delta q z') := by
  refine max_le ?_ ?_
  · exact (abs_combo_le ha hb).trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
  · exact (delta_convex hq hz hz' ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

lemma convex_body {q : ℝ} (hq : 0 < q) : Convex ℝ (body q) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have e : ∀ i, (a • x + b • y) i = a * x i + b * y i := fun i => by simp
  simp only [body, mem_ofPred_eq, e]
  refine ⟨abs_combo_lt_one hx0 hy0 ha hb hab, ?_⟩
  have hmx := max_abs_delta_convex hq (y := x 1) (y' := y 1) hx0 hy0 ha hb hab
  have h1 := mul_le_mul_of_nonneg_left hx1 ha
  have h2 := mul_le_mul_of_nonneg_left hy1 hb
  have := abs_combo_le (z := x 2) (z' := y 2) ha hb
  linarith

lemma isClosed_body {q : ℝ} (hq : 0 < q) : IsClosed (body q) := by
  rw [body_eq hq]
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin 3) | |x 1| + |x 2| ≤ 1} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin 3) |
      |x 0| ≤ (1 - |x 2|) * (√q * (1 - |x 0|))} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact h1.inter h2

lemma isCompact_body {q : ℝ} (hq : 0 < q) : IsCompact (body q) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_body hq) ?_
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2)).subset ?_
  intro x hx
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h := abs_le_one_of_mem_body hx
  simp only [Real.norm_eq_abs]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]

lemma zero_mem_interior_body {q : ℝ} (hq : 0 < q) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (body q) := by
  have hsq := Real.sqrt_pos.2 hq
  set U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | |x 0| < min (1 / 2) (√q / 4)} ∩ ({x | |x 1| < 1 / 2} ∩ {x | |x 2| < 1 / 2}) with hU
  have hUo : IsOpen U :=
    (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ U := by
    simp only [hU, mem_inter_iff, mem_ofPred_eq, PiLp.zero_apply, abs_zero]
    exact ⟨lt_min (by norm_num) (by positivity), by norm_num, by norm_num⟩
  refine mem_interior.2 ⟨U, ?_, hUo, h0⟩
  rintro x ⟨hx0, hx1, hx2⟩
  simp only [mem_ofPred_eq] at hx0 hx1 hx2
  have hx0a : |x 0| < 1 / 2 := hx0.trans_le (min_le_left _ _)
  have hx0b : |x 0| < √q / 4 := hx0.trans_le (min_le_right _ _)
  have hx0' : |x 0| < 1 := by linarith
  refine ⟨hx0', ?_⟩
  have hd : delta q (x 0) ≤ 1 / 2 := by
    rw [delta_le_iff hq hx0']
    nlinarith
  have := max_le hx1.le hd
  linarith

/-- `K_q` is a centrally symmetric convex body. -/
theorem body_isSymmConvexBody {q : ℝ} (hq : 0 < q) : IsSymmConvexBody (body q) := by
  refine ⟨convex_body hq, isCompact_body hq, ⟨0, zero_mem_interior_body hq⟩, ?_⟩
  rintro x ⟨h0, h⟩
  simp only [body, mem_ofPred_eq, PiLp.neg_apply, abs_neg, delta_neg]
  exact ⟨h0, h⟩

end ThreeDim

end BNT
