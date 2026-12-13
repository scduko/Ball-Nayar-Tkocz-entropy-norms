/-
# Differentiating entropy exponentials along a family of densities

Let `P t z` be a family of positive densities with first and second derivatives `P' t z` and
`P'' t z` in `t`, satisfying Gaussian bounds and polynomial bounds on `P'/P`, `P''/P`, locally
uniformly in `t`. Then `t ↦ N_q(P t)` is twice differentiable, and its second derivative has
the sign of `secondVar1 q (P t) (P' t) (P'' t)`. Hence if this quantity is nonnegative for all
`t`, then `t ↦ N_q(P t)` is convex.
-/
import BNT.Sections

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- A smooth one-parameter family of densities with the bounds needed to differentiate
`∫ P^q` and `∫ P log P` twice under the integral sign. -/
structure GoodFamily (P P' P'' : ℝ → ℝ → ℝ) : Prop where
  pos : ∀ t z, 0 < P t z
  hasDerivAt₁ : ∀ t z, HasDerivAt (fun s => P s z) (P' t z) t
  hasDerivAt₂ : ∀ t z, HasDerivAt (fun s => P' s z) (P'' t z) t
  cont : ∀ t, Continuous (P t) ∧ Continuous (P' t) ∧ Continuous (P'' t)
  bound : ∀ T : ℝ, ∃ C c : ℝ, ∃ k : ℕ, 0 < c ∧ ∀ t, |t| ≤ T → ∀ z,
    P t z ≤ C * Real.exp (-c * z ^ 2) ∧ Real.exp (-C * (1 + z ^ 2)) ≤ P t z ∧
      |P' t z| ≤ C * (1 + |z|) ^ k * P t z ∧ |P'' t z| ≤ C * (1 + |z|) ^ k * P t z

/-! ### Polynomial–Gaussian domination and differentiation under the integral -/

/-- `R t z` is bounded by a polynomial in `|z|`, locally uniformly in `t`. -/
def PolyBdd (R : ℝ → ℝ → ℝ) : Prop :=
  ∀ T : ℝ, ∃ A : ℝ, ∃ N : ℕ, ∀ t, |t| ≤ T → ∀ z, |R t z| ≤ A * (1 + |z|) ^ N

/-- `F t z` is bounded by a polynomial in `|z|` times a Gaussian, locally uniformly in `t`. -/
def PolyGaussDom (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ T : ℝ, ∃ B a : ℝ, ∃ N : ℕ, 0 < a ∧ ∀ t, |t| ≤ T → ∀ z,
    |F t z| ≤ B * (1 + |z|) ^ N * Real.exp (-a * z ^ 2)

lemma one_add_abs_pow_le (z : ℝ) (N : ℕ) : (1 + |z|) ^ N ≤ 2 ^ N * (1 + |z| ^ N) := by
  rcases le_total |z| 1 with hz | hz
  · calc (1 + |z|) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ ≤ 2 ^ N * (1 + |z| ^ N) :=
        le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (abs_nonneg z) N])
  · calc (1 + |z|) ^ N ≤ (2 * |z|) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ = 2 ^ N * |z| ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + |z| ^ N) := by gcongr; linarith

/-- A polynomial times a Gaussian is integrable. -/
lemma integrable_one_add_abs_pow_mul_exp (N : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : ℝ => (1 + |z|) ^ N * Real.exp (-a * z ^ 2)) := by
  have h1 : Integrable (fun z : ℝ => z ^ N * Real.exp (-a * z ^ 2)) := by
    have := integrable_rpow_mul_exp_neg_mul_sq ha (s := (N : ℝ))
      (by have := N.cast_nonneg (α := ℝ); linarith)
    simpa [Real.rpow_natCast] using this
  have h2 : Integrable (fun z : ℝ =>
      2 ^ N * (Real.exp (-a * z ^ 2) + |z ^ N * Real.exp (-a * z ^ 2)|)) :=
    ((integrable_exp_neg_mul_sq ha).add h1.abs).const_mul _
  refine h2.mono' ?_ ?_
  · exact (by fun_prop : Continuous fun z : ℝ =>
      (1 + |z|) ^ N * Real.exp (-a * z ^ 2)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)]
    calc (1 + |z|) ^ N * Real.exp (-a * z ^ 2)
        ≤ 2 ^ N * (1 + |z| ^ N) * Real.exp (-a * z ^ 2) :=
          mul_le_mul_of_nonneg_right (one_add_abs_pow_le z N) (Real.exp_pos _).le
      _ = _ := by ring

lemma PolyBdd.const (c : ℝ) : PolyBdd (fun _ _ => c) :=
  fun _ => ⟨|c|, 0, fun _ _ _ => by simp⟩

lemma PolyBdd.neg {R : ℝ → ℝ → ℝ} (hR : PolyBdd R) : PolyBdd (fun t z => -R t z) := by
  intro T
  obtain ⟨A, N, hA⟩ := hR T
  exact ⟨A, N, fun t ht z => by simpa using hA t ht z⟩

lemma PolyBdd.add {R S : ℝ → ℝ → ℝ} (hR : PolyBdd R) (hS : PolyBdd S) :
    PolyBdd (fun t z => R t z + S t z) := by
  intro T
  obtain ⟨A, N, hA⟩ := hR T
  obtain ⟨B, M, hB⟩ := hS T
  refine ⟨A + B, N + M, fun t ht z => ?_⟩
  have h1 : 1 ≤ 1 + |z| := by linarith [abs_nonneg z]
  have hA' := hA t ht z
  have hB' := hB t ht z
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hA') (by positivity)
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hB') (by positivity)
  calc |R t z + S t z| ≤ |R t z| + |S t z| := abs_add_le _ _
    _ ≤ A * (1 + |z|) ^ N + B * (1 + |z|) ^ M := add_le_add hA' hB'
    _ ≤ A * (1 + |z|) ^ (N + M) + B * (1 + |z|) ^ (N + M) :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_add_right N M)) hA0)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_add_left M N)) hB0)
    _ = (A + B) * (1 + |z|) ^ (N + M) := by ring

lemma PolyBdd.mul {R S : ℝ → ℝ → ℝ} (hR : PolyBdd R) (hS : PolyBdd S) :
    PolyBdd (fun t z => R t z * S t z) := by
  intro T
  obtain ⟨A, N, hA⟩ := hR T
  obtain ⟨B, M, hB⟩ := hS T
  refine ⟨A * B, N + M, fun t ht z => ?_⟩
  have hA' := hA t ht z
  have hB' := hB t ht z
  rw [abs_mul]
  calc |R t z| * |S t z| ≤ (A * (1 + |z|) ^ N) * (B * (1 + |z|) ^ M) :=
        mul_le_mul hA' hB' (abs_nonneg _) ((abs_nonneg _).trans hA')
    _ = A * B * (1 + |z|) ^ (N + M) := by ring

lemma PolyBdd.polyGaussDom_mul {R W : ℝ → ℝ → ℝ} (hR : PolyBdd R) (hW : PolyGaussDom W) :
    PolyGaussDom (fun t z => R t z * W t z) := by
  intro T
  obtain ⟨A, N, hA⟩ := hR T
  obtain ⟨B, a, M, ha, hB⟩ := hW T
  refine ⟨A * B, a, N + M, ha, fun t ht z => ?_⟩
  have hA' := hA t ht z
  have hB' := hB t ht z
  rw [abs_mul]
  calc |R t z| * |W t z| ≤ (A * (1 + |z|) ^ N) * (B * (1 + |z|) ^ M * Real.exp (-a * z ^ 2)) :=
        mul_le_mul hA' hB' (abs_nonneg _) ((abs_nonneg _).trans hA')
    _ = A * B * (1 + |z|) ^ (N + M) * Real.exp (-a * z ^ 2) := by ring

lemma PolyGaussDom.congr {F G : ℝ → ℝ → ℝ} (hF : PolyGaussDom F) (he : ∀ t z, F t z = G t z) :
    PolyGaussDom G := by
  intro T
  obtain ⟨B, a, N, ha, hB⟩ := hF T
  exact ⟨B, a, N, ha, fun t ht z => he t z ▸ hB t ht z⟩

lemma PolyGaussDom.integrable {F : ℝ → ℝ → ℝ} (hF : PolyGaussDom F)
    (hc : ∀ t, Continuous (F t)) (t : ℝ) : Integrable (F t) := by
  obtain ⟨B, a, N, ha, hB⟩ := hF |t|
  refine ((integrable_one_add_abs_pow_mul_exp N ha).const_mul B).mono'
    (hc t).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, ← mul_assoc]
  exact hB t le_rfl z

/-- Differentiation under the integral sign for families dominated by a polynomial times a
Gaussian, locally uniformly in the parameter. -/
lemma hasDerivAt_integral_of_polyGaussDom {F F' : ℝ → ℝ → ℝ} (hF : PolyGaussDom F)
    (hF' : PolyGaussDom F') (hc : ∀ t, Continuous (F t)) (hc' : ∀ t, Continuous (F' t))
    (hd : ∀ t z, HasDerivAt (fun s => F s z) (F' t z) t) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ z, F t z) (∫ z, F' t₀ z) t₀ := by
  obtain ⟨B, a, N, ha, hB⟩ := hF' (|t₀| + 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ one_pos)
    (Filter.Eventually.of_forall fun t => (hc t).aestronglyMeasurable) (hF.integrable hc t₀)
    (hc' t₀).aestronglyMeasurable
    (bound := fun z => B * ((1 + |z|) ^ N * Real.exp (-a * z ^ 2))) ?_
    ((integrable_one_add_abs_pow_mul_exp N ha).const_mul B)
    (Filter.Eventually.of_forall fun z t _ => hd t z)).2
  refine Filter.Eventually.of_forall fun z t ht => ?_
  rw [Real.norm_eq_abs, ← mul_assoc]
  refine hB t ?_ z
  rw [Metric.mem_ball, Real.dist_eq] at ht
  linarith [abs_sub_abs_le_abs_sub t t₀]

/-- Convexity on `ℝ` from a nonnegative second derivative. -/
lemma convexOn_univ_of_hasDerivAt2 {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (h0 : ∀ x, 0 ≤ f'' x) : ConvexOn ℝ univ f := by
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt).continuousOn
    (fun x _ => (h1 x).hasDerivWithinAt) (fun x _ => (h2 x).hasDerivWithinAt) (fun x _ => h0 x)

/-- If `I > 0` is twice differentiable and `(1-q)⁻¹ (I I'' + q/(1-q) I'²) ≥ 0`, then
`I ^ (1-q)⁻¹` is convex. -/
lemma convexOn_rpow_of_hasDerivAt {I I' I'' : ℝ → ℝ} {q : ℝ} (hq : q ≠ 1)
    (hI : ∀ t, HasDerivAt I (I' t) t) (hI' : ∀ t, HasDerivAt I' (I'' t) t)
    (hpos : ∀ t, 0 < I t)
    (hsv : ∀ t, 0 ≤ (1 - q)⁻¹ * (I t * I'' t + q / (1 - q) * I' t ^ 2)) :
    ConvexOn ℝ univ (fun t => I t ^ (1 - q)⁻¹) := by
  set e := (1 - q)⁻¹ with he
  have hq' : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have he1 : e - 1 = q / (1 - q) := by rw [he]; field_simp; ring
  refine convexOn_univ_of_hasDerivAt2 (f' := fun t => e * I t ^ (e - 1) * I' t)
    (f'' := fun t => e * ((e - 1) * I t ^ (e - 1 - 1) * I' t * I' t + I t ^ (e - 1) * I'' t))
    (fun t => ?_) (fun t => ?_) (fun t => ?_)
  · convert (hI t).rpow_const (p := e) (Or.inl (hpos t).ne') using 1
    ring
  · convert (((hI t).rpow_const (p := e - 1) (Or.inl (hpos t).ne')).const_mul e).mul (hI' t)
      using 1
    ring
  · have h1 : I t ^ (e - 1) = I t ^ (e - 1 - 1) * I t := by
      rw [← Real.rpow_add_one (hpos t).ne', sub_add_cancel]
    have key : e * ((e - 1) * I t ^ (e - 1 - 1) * I' t * I' t + I t ^ (e - 1) * I'' t) =
        I t ^ (e - 1 - 1) * (e * (I t * I'' t + q / (1 - q) * I' t ^ 2)) := by
      rw [h1, he1]; ring
    show 0 ≤ e * ((e - 1) * I t ^ (e - 1 - 1) * I' t * I' t + I t ^ (e - 1) * I'' t)
    rw [key]
    exact mul_nonneg (Real.rpow_nonneg (hpos t).le _) (hsv t)

/-- If `H` is twice differentiable and `H'' + H'² ≥ 0`, then `exp H` is convex. -/
lemma convexOn_exp_of_hasDerivAt {H H' H'' : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (H' t) t)
    (hH' : ∀ t, HasDerivAt H' (H'' t) t) (hsv : ∀ t, 0 ≤ H'' t + H' t ^ 2) :
    ConvexOn ℝ univ (fun t => Real.exp (H t)) := by
  refine convexOn_univ_of_hasDerivAt2 (f' := fun t => Real.exp (H t) * H' t)
    (f'' := fun t => Real.exp (H t) * H' t * H' t + Real.exp (H t) * H'' t)
    (fun t => (hH t).exp) (fun t => ((hH t).exp).mul (hH' t)) fun t => ?_
  have : Real.exp (H t) * H' t * H' t + Real.exp (H t) * H'' t =
      Real.exp (H t) * (H'' t + H' t ^ 2) := by ring
  show 0 ≤ Real.exp (H t) * H' t * H' t + Real.exp (H t) * H'' t
  rw [this]
  exact mul_nonneg (Real.exp_pos _).le (hsv t)

namespace GoodFamily

variable {P P' P'' : ℝ → ℝ → ℝ}

lemma polyBdd_ratio₁ (h : GoodFamily P P' P'') : PolyBdd (fun t z => P' t z / P t z) := by
  intro T
  obtain ⟨C, c, k, -, hb⟩ := h.bound T
  refine ⟨C, k, fun t ht z => ?_⟩
  have hP := h.pos t z
  rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
  exact (hb t ht z).2.2.1

lemma polyBdd_ratio₂ (h : GoodFamily P P' P'') : PolyBdd (fun t z => P'' t z / P t z) := by
  intro T
  obtain ⟨C, c, k, -, hb⟩ := h.bound T
  refine ⟨C, k, fun t ht z => ?_⟩
  have hP := h.pos t z
  rw [abs_div, abs_of_pos hP, div_le_iff₀ hP]
  exact (hb t ht z).2.2.2

lemma polyBdd_log (h : GoodFamily P P' P'') : PolyBdd (fun t z => Real.log (P t z)) := by
  intro T
  obtain ⟨C, c, k, hc, hb⟩ := h.bound T
  refine ⟨C + |Real.log C|, 2, fun t ht z => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hb t ht z
  have hP := h.pos t z
  have hC : 0 < C := by
    by_contra hC
    push Not at hC
    have := mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos (-c * z ^ 2)).le
    linarith
  have hup : Real.log (P t z) ≤ Real.log C := by
    calc Real.log (P t z) ≤ Real.log (C * Real.exp (-c * z ^ 2)) := Real.log_le_log hP h1
      _ = Real.log C + -c * z ^ 2 := by
        rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ Real.log C := by nlinarith [sq_nonneg z]
  have hlow : -C * (1 + z ^ 2) ≤ Real.log (P t z) := by
    calc -C * (1 + z ^ 2) = Real.log (Real.exp (-C * (1 + z ^ 2))) := (Real.log_exp _).symm
      _ ≤ Real.log (P t z) := Real.log_le_log (Real.exp_pos _) h2
  have hz1 : 1 ≤ (1 + |z|) ^ 2 := by nlinarith [abs_nonneg z]
  have hz2 : 1 + z ^ 2 ≤ (1 + |z|) ^ 2 := by nlinarith [abs_nonneg z, sq_abs z]
  have hX : 0 ≤ (1 + |z|) ^ 2 := by positivity
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hz2 hC.le,
      mul_nonneg (abs_nonneg (Real.log C)) hX]
  · nlinarith [mul_le_mul_of_nonneg_left hz1 (abs_nonneg (Real.log C)), mul_nonneg hC.le hX,
      le_abs_self (Real.log C)]

lemma polyGaussDom_rpow (h : GoodFamily P P' P'') {q : ℝ} (hq : 0 < q) :
    PolyGaussDom (fun t z => P t z ^ q) := by
  intro T
  obtain ⟨C, c, k, hc, hb⟩ := h.bound T
  refine ⟨C ^ q, c * q, 0, mul_pos hc hq, fun t ht z => ?_⟩
  have hP := h.pos t z
  have h1 := (hb t ht z).1
  have hC : 0 ≤ C := by
    by_contra hC
    push Not at hC
    have := mul_neg_of_neg_of_pos hC (Real.exp_pos (-c * z ^ 2))
    linarith
  rw [abs_of_pos (Real.rpow_pos_of_pos hP q), pow_zero, mul_one]
  calc P t z ^ q ≤ (C * Real.exp (-c * z ^ 2)) ^ q := Real.rpow_le_rpow hP.le h1 hq.le
    _ = C ^ q * Real.exp (-(c * q) * z ^ 2) := by
      rw [Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2
      ring

end GoodFamily

/-- If the second variation is nonnegative everywhere, the entropy exponential is convex. -/
theorem GoodFamily.convexOn_entropyPow {P P' P'' : ℝ → ℝ → ℝ} (h : GoodFamily P P' P'')
    {q : ℝ} (hq : 0 < q) (hsv : ∀ t, 0 ≤ secondVar1 q (P t) (P' t) (P'' t)) :
    ConvexOn ℝ univ (fun t => entropyPow q (P t)) := by
  have hcP : ∀ t, Continuous (P t) := fun t => (h.cont t).1
  have hcP' : ∀ t, Continuous (P' t) := fun t => (h.cont t).2.1
  have hcP'' : ∀ t, Continuous (P'' t) := fun t => (h.cont t).2.2
  have hne : ∀ t z, P t z ≠ 0 := fun t z => (h.pos t z).ne'
  by_cases hq1 : q = 1
  · subst hq1
    have hW : PolyGaussDom P :=
      (h.polyGaussDom_rpow one_pos).congr fun t z => Real.rpow_one (P t z)
    have hF₀ : PolyGaussDom (fun t z => Real.negMulLog (P t z)) :=
      (h.polyBdd_log.neg.polyGaussDom_mul hW).congr fun t z => by rw [Real.negMulLog]; ring
    have hF₁ : PolyGaussDom (fun t z => -((1 + Real.log (P t z)) * P' t z)) :=
      ((((PolyBdd.const 1).add h.polyBdd_log).mul h.polyBdd_ratio₁).neg.polyGaussDom_mul
        hW).congr fun t z => by have := hne t z; field_simp
    have hF₂ : PolyGaussDom
        (fun t z => -(P' t z ^ 2 / P t z + (1 + Real.log (P t z)) * P'' t z)) :=
      (((h.polyBdd_ratio₁.mul h.polyBdd_ratio₁).add (((PolyBdd.const 1).add
        h.polyBdd_log).mul h.polyBdd_ratio₂)).neg.polyGaussDom_mul hW).congr fun t z => by
          have := hne t z; field_simp
    have hc₀ : ∀ t, Continuous (fun z => Real.negMulLog (P t z)) := fun t =>
      Real.continuous_negMulLog.comp (hcP t)
    have hc₁ : ∀ t, Continuous (fun z => -((1 + Real.log (P t z)) * P' t z)) := fun t =>
      ((continuous_const.add ((hcP t).log (hne t))).mul (hcP' t)).neg
    have hc₂ : ∀ t, Continuous
        (fun z => -(P' t z ^ 2 / P t z + (1 + Real.log (P t z)) * P'' t z)) := fun t =>
      ((((hcP' t).pow 2).div (hcP t) (hne t)).add
        ((continuous_const.add ((hcP t).log (hne t))).mul (hcP'' t))).neg
    have hd₀ : ∀ t z, HasDerivAt (fun s => Real.negMulLog (P s z))
        (-((1 + Real.log (P t z)) * P' t z)) t := fun t z => by
      refine ((Real.hasDerivAt_negMulLog (hne t z)).comp t (h.hasDerivAt₁ t z)).congr_deriv ?_
      ring
    have hd₁ : ∀ t z, HasDerivAt (fun s => -((1 + Real.log (P s z)) * P' s z))
        (-(P' t z ^ 2 / P t z + (1 + Real.log (P t z)) * P'' t z)) t := fun t z => by
      convert ((((h.hasDerivAt₁ t z).log (hne t z)).const_add 1).mul (h.hasDerivAt₂ t z)).neg
        using 1
      ring
    have hfun : (fun t => entropyPow 1 (P t)) =
        fun t => Real.exp (∫ z, Real.negMulLog (P t z)) :=
      funext fun t => by rw [entropyPow, ite_eq_left rfl]
    rw [hfun]
    refine convexOn_exp_of_hasDerivAt
      (hasDerivAt_integral_of_polyGaussDom hF₀ hF₁ hc₀ hc₁ hd₀)
      (hasDerivAt_integral_of_polyGaussDom hF₁ hF₂ hc₁ hc₂ hd₁) fun t => ?_
    have := hsv t
    rw [secondVar1, ite_eq_left rfl] at this
    simpa only [integral_neg] using this
  · have hcr : ∀ (r : ℝ) t, Continuous (fun z => P t z ^ r) := fun r t =>
      (hcP t).rpow_const fun z => Or.inl (hne t z)
    have hF₀ : PolyGaussDom (fun t z => P t z ^ q) := h.polyGaussDom_rpow hq
    have hF₁ : PolyGaussDom (fun t z => q * P t z ^ (q - 1) * P' t z) :=
      (((PolyBdd.const q).mul h.polyBdd_ratio₁).polyGaussDom_mul hF₀).congr fun t z => by
        rw [Real.rpow_sub_one (hne t z)]
        ring
    have hF₂ : PolyGaussDom (fun t z =>
        q * (q - 1) * P t z ^ (q - 2) * P' t z ^ 2 + q * P t z ^ (q - 1) * P'' t z) :=
      ((((PolyBdd.const (q * (q - 1))).mul (h.polyBdd_ratio₁.mul h.polyBdd_ratio₁)).add
        ((PolyBdd.const q).mul h.polyBdd_ratio₂)).polyGaussDom_mul hF₀).congr fun t z => by
          rw [Real.rpow_sub (h.pos t z) q 2, Real.rpow_sub_one (hne t z), Real.rpow_two]
          ring
    have hc₀ : ∀ t, Continuous (fun z => P t z ^ q) := hcr q
    have hc₁ : ∀ t, Continuous (fun z => q * P t z ^ (q - 1) * P' t z) := fun t =>
      (continuous_const.mul (hcr _ t)).mul (hcP' t)
    have hc₂ : ∀ t, Continuous (fun z =>
        q * (q - 1) * P t z ^ (q - 2) * P' t z ^ 2 + q * P t z ^ (q - 1) * P'' t z) := fun t =>
      ((continuous_const.mul (hcr _ t)).mul ((hcP' t).pow 2)).add
        ((continuous_const.mul (hcr _ t)).mul (hcP'' t))
    have hd₀ : ∀ t z, HasDerivAt (fun s => P s z ^ q) (q * P t z ^ (q - 1) * P' t z) t :=
      fun t z => by
        convert (h.hasDerivAt₁ t z).rpow_const (p := q) (Or.inl (hne t z)) using 1
        ring
    have hd₁ : ∀ t z, HasDerivAt (fun s => q * P s z ^ (q - 1) * P' s z)
        (q * (q - 1) * P t z ^ (q - 2) * P' t z ^ 2 + q * P t z ^ (q - 1) * P'' t z) t :=
      fun t z => by
        convert (((h.hasDerivAt₁ t z).rpow_const (p := q - 1) (Or.inl (hne t z))).const_mul
          q).mul (h.hasDerivAt₂ t z) using 1
        rw [show q - 1 - 1 = q - 2 by ring]
        ring
    have hpos : ∀ t, 0 < ∫ z, P t z ^ q := fun t => by
      have hnn : ∀ z, 0 ≤ P t z ^ q := fun z => (Real.rpow_pos_of_pos (h.pos t z) q).le
      rw [integral_pos_iff_support_of_nonneg hnn (hF₀.integrable hc₀ t)]
      have : Function.support (fun z => P t z ^ q) = univ :=
        Function.support_eq_univ fun z => (Real.rpow_pos_of_pos (h.pos t z) q).ne'
      rw [this, Real.volume_univ]
      exact ENNReal.zero_lt_top
    have hfun : (fun t => entropyPow q (P t)) = fun t => (∫ z, P t z ^ q) ^ (1 - q)⁻¹ :=
      funext fun t => by rw [entropyPow, ite_eq_right hq1]
    rw [hfun]
    refine convexOn_rpow_of_hasDerivAt (I := fun t => ∫ z, P t z ^ q) hq1
      (hasDerivAt_integral_of_polyGaussDom hF₀ hF₁ hc₀ hc₁ hd₀)
      (hasDerivAt_integral_of_polyGaussDom hF₁ hF₂ hc₁ hc₂ hd₁) hpos fun t => ?_
    have := hsv t
    rw [secondVar1, ite_eq_right hq1] at this
    exact this

end BNT
