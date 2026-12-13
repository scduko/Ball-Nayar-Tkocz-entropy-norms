/-
# Mixtures of Gaussian kernels over a seed

For a seed `f₀` (`IsSeed f₀ R`) we study `seedMix σ f₀ i k t z = ∫ x', f₀ x' * kernD σ i k t z x'`.
Since the seed is integrable and vanishes outside the box `[-R, R]²`, on which the kernels are
uniformly bounded, we may differentiate under the integral sign:
* `∂_z seedMix i k = seedMix (i+1) k` and `∂_t seedMix i k = -seedMix (i+1) (k+1)` for `i ≤ 2`;
* `seedMix i k` is jointly continuous in `(t, z)` for `i ≤ 3`;
* Gaussian upper and lower bounds for the mass `seedMix 0 0`, and ratio bounds
  `|seedMix i k| ≤ C (1 + |z|)^N seedMix 0 0`, locally uniformly in `t`.
-/
import BNT.RegularDefs
import BNT.Kernel

open MeasureTheory Real Set Filter Topology

namespace BNT

lemma continuous_gauss1' (s : ℝ) : Continuous (gauss1 s) := by
  unfold gauss1
  fun_prop

/-- The kernels are (strongly) measurable in the seed variable. -/
lemma stronglyMeasurable_kernD (σ : ℝ) (i k : ℕ) (t z : ℝ) :
    StronglyMeasurable (fun x' : ℝ × ℝ => kernD σ i k t z x') := by
  have h1 := continuous_gaussD σ i
  have h2 := continuous_gauss1' σ
  have hc : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      p.2 ^ k * (gaussD σ i (z - t * p.2 - p.1.1) * gauss1 σ (p.2 - p.1.2))) := by
    fun_prop
  exact hc.stronglyMeasurable.integral_prod_right' (ν := volume)

/-! ### Elementary Gaussian bounds -/

lemma gauss1_le_of_le {σ s s₁ : ℝ} (hσ : 0 < σ) (hs : σ ≤ s) (hs₁ : s ≤ s₁) (u : ℝ) :
    gauss1 s u ≤ (Real.sqrt (2 * π) * σ)⁻¹ * Real.exp (-(u ^ 2) / (2 * s₁ ^ 2)) := by
  unfold gauss1
  have hs0 : 0 < s := hσ.trans_le hs
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · gcongr
  · apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    gcongr

lemma le_gauss1_of_le {σ s s₁ : ℝ} (hσ : 0 < σ) (hs : σ ≤ s) (hs₁ : s ≤ s₁) (u : ℝ) :
    (Real.sqrt (2 * π) * s₁)⁻¹ * Real.exp (-(u ^ 2) / (2 * σ ^ 2)) ≤ gauss1 s u := by
  unfold gauss1
  have hs0 : 0 < s := hσ.trans_le hs
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · gcongr
  · apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    gcongr

lemma le_mul_sqrt_one_add_sq {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : σ ≤ σ * Real.sqrt (1 + t ^ 2) :=
  le_mul_of_one_le_right hσ.le (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg t]))

lemma mul_sqrt_one_add_sq_le {σ t T : ℝ} (hσ : 0 < σ) (ht : |t| ≤ T) :
    σ * Real.sqrt (1 + t ^ 2) ≤ σ * Real.sqrt (1 + T ^ 2) := by
  have h := sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hσ.le

lemma kernD_zero_zero_pos {σ : ℝ} (hσ : 0 < σ) (t z : ℝ) (x' : ℝ × ℝ) :
    0 < kernD σ 0 0 t z x' := by
  rw [kernD_zero_zero hσ]
  exact gauss1_pos (by positivity) _

/-- Mixture of the kernel `kernD σ i k` over the seed `f₀`. -/
noncomputable def seedMix (σ : ℝ) (f₀ : ℝ × ℝ → ℝ) (i k : ℕ) (t z : ℝ) : ℝ :=
  ∫ x', f₀ x' * kernD σ i k t z x'

namespace IsSeed

variable {f₀ : ℝ × ℝ → ℝ} {R σ : ℝ}

/-- An inequality between functions on the box `[-R, R]²` transfers to the products with the
seed everywhere. -/
lemma mul_le_mul_of_box (hf₀ : IsSeed f₀ R) {g h : ℝ × ℝ → ℝ}
    (hgh : ∀ x' : ℝ × ℝ, |x'.1| ≤ R → |x'.2| ≤ R → g x' ≤ h x') (x' : ℝ × ℝ) :
    f₀ x' * g x' ≤ f₀ x' * h x' := by
  by_cases hx : f₀ x' = 0
  · simp [hx]
  · obtain ⟨h1, h2⟩ := hf₀.support x' hx
    exact mul_le_mul_of_nonneg_left (hgh x' h1 h2) (hf₀.nonneg x')

variable (hσ : 0 < σ) (hf₀ : IsSeed f₀ R)
include hσ hf₀

lemma exists_abs_mul_kernD_le {i : ℕ} (hi : i ≤ 3) (k : ℕ) :
    ∃ C, ∀ t z : ℝ, ∀ x' : ℝ × ℝ, |f₀ x' * kernD σ i k t z x'| ≤ C * f₀ x' := by
  obtain ⟨C, hC⟩ := abs_kernD_le_const hσ hi k R
  refine ⟨C, fun t z x' => ?_⟩
  rw [abs_mul, abs_of_nonneg (hf₀.nonneg x'), mul_comm C]
  exact hf₀.mul_le_mul_of_box (g := fun x' => |kernD σ i k t z x'|) (h := fun _ => C)
    (fun x' _ h2 => hC t z x' h2) x'

lemma integrable_mul_kernD {i : ℕ} (hi : i ≤ 3) (k : ℕ) (t z : ℝ) :
    Integrable (fun x' => f₀ x' * kernD σ i k t z x') := by
  obtain ⟨C, hC⟩ := hf₀.exists_abs_mul_kernD_le hσ hi k
  refine Integrable.mono' (hf₀.integrable.const_mul C) ?_ ?_
  · exact hf₀.integrable.aestronglyMeasurable.mul
      (stronglyMeasurable_kernD σ i k t z).aestronglyMeasurable
  · exact Eventually.of_forall fun x' => by simpa [Real.norm_eq_abs] using hC t z x'

/-- Differentiation in `z` under the seed integral. -/
lemma hasDerivAt_seedMix_z {i : ℕ} (hi : i ≤ 2) (k : ℕ) (t z : ℝ) :
    HasDerivAt (fun z => seedMix σ f₀ i k t z) (seedMix σ f₀ (i + 1) k t z) z := by
  obtain ⟨C, hC⟩ := hf₀.exists_abs_mul_kernD_le hσ (show i + 1 ≤ 3 by omega) k
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := z)
    (F := fun z x' => f₀ x' * kernD σ i k t z x')
    (F' := fun z x' => f₀ x' * kernD σ (i + 1) k t z x')
    (bound := fun x' => C * f₀ x') univ_mem
    (Eventually.of_forall fun z =>
      (hf₀.integrable_mul_kernD hσ (by omega) k t z).aestronglyMeasurable)
    (hf₀.integrable_mul_kernD hσ (by omega) k t z)
    (hf₀.integrable_mul_kernD hσ (by omega) k t z).aestronglyMeasurable
    (Eventually.of_forall fun x' z _ => by simpa [Real.norm_eq_abs] using hC t z x')
    (hf₀.integrable.const_mul C)
    (Eventually.of_forall fun x' z _ =>
      (hasDerivAt_kernD_z hσ hi k t z x').const_mul (f₀ x'))).2

/-- Differentiation in `t` under the seed integral (transport equation). -/
lemma hasDerivAt_seedMix_t {i : ℕ} (hi : i ≤ 2) (k : ℕ) (t z : ℝ) :
    HasDerivAt (fun t => seedMix σ f₀ i k t z) (-seedMix σ f₀ (i + 1) (k + 1) t z) t := by
  obtain ⟨C, hC⟩ := hf₀.exists_abs_mul_kernD_le hσ (show i + 1 ≤ 3 by omega) (k + 1)
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t)
    (F := fun t x' => f₀ x' * kernD σ i k t z x')
    (F' := fun t x' => -(f₀ x' * kernD σ (i + 1) (k + 1) t z x'))
    (bound := fun x' => C * f₀ x') univ_mem
    (Eventually.of_forall fun t =>
      (hf₀.integrable_mul_kernD hσ (by omega) k t z).aestronglyMeasurable)
    (hf₀.integrable_mul_kernD hσ (by omega) k t z)
    (hf₀.integrable_mul_kernD hσ (i := i + 1) (by omega) (k + 1) t z).neg.aestronglyMeasurable
    (Eventually.of_forall fun x' t _ => by simpa [Real.norm_eq_abs] using hC t z x')
    (hf₀.integrable.const_mul C)
    (Eventually.of_forall fun x' t _ => by
      simpa [mul_neg] using (hasDerivAt_kernD_t hσ hi k t z x').const_mul (f₀ x'))).2
  simpa [seedMix, integral_neg] using this

/-- Joint continuity of the mixtures. -/
lemma continuous_seedMix {i : ℕ} (hi : i ≤ 3) (k : ℕ) :
    Continuous (fun p : ℝ × ℝ => seedMix σ f₀ i k p.1 p.2) := by
  obtain ⟨C, hC⟩ := hf₀.exists_abs_mul_kernD_le hσ hi k
  exact continuous_of_dominated
    (fun p => (hf₀.integrable_mul_kernD hσ hi k p.1 p.2).aestronglyMeasurable)
    (fun p => Eventually.of_forall fun x' => by simpa [Real.norm_eq_abs] using hC p.1 p.2 x')
    (hf₀.integrable.const_mul C)
    (Eventually.of_forall fun x' => continuous_const.mul (continuous_kernD hσ hi k x'))

lemma continuous_seedMix_z {i : ℕ} (hi : i ≤ 3) (k : ℕ) (t : ℝ) :
    Continuous (fun z => seedMix σ f₀ i k t z) := by
  have h1 := hf₀.continuous_seedMix hσ hi k
  have h2 : Continuous (fun z : ℝ => (t, z)) := by fun_prop
  have h3 := h1.comp h2
  simp only [Function.comp_def] at h3
  exact h3

lemma deriv_seedMix_z {i : ℕ} (hi : i ≤ 2) (k : ℕ) (t : ℝ) :
    deriv (fun z => seedMix σ f₀ i k t z) = fun z => seedMix σ f₀ (i + 1) k t z :=
  funext fun z => (hf₀.hasDerivAt_seedMix_z hσ hi k t z).deriv

lemma iteratedDeriv_seedMix_z (k : ℕ) (t : ℝ) {m : ℕ} (hm : m ≤ 2) :
    iteratedDeriv m (fun z => seedMix σ f₀ 0 k t z) = fun z => seedMix σ f₀ m k t z := by
  interval_cases m
  · simp
  · rw [iteratedDeriv_one, hf₀.deriv_seedMix_z hσ (by norm_num)]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hf₀.deriv_seedMix_z hσ (by norm_num),
      hf₀.deriv_seedMix_z hσ (by norm_num)]

lemma contDiff_seedMix_z (k : ℕ) (t : ℝ) : ContDiff ℝ 2 (fun z => seedMix σ f₀ 0 k t z) := by
  refine contDiff_of_differentiable_iteratedDeriv (n := 2) fun m hm => ?_
  have hm' : m ≤ 2 := by exact_mod_cast hm
  rw [hf₀.iteratedDeriv_seedMix_z hσ k t hm']
  exact fun z => (hf₀.hasDerivAt_seedMix_z hσ hm' k t z).differentiableAt

/-! ### Bounds -/

lemma seedMix_zero_zero_nonneg (t z : ℝ) : 0 ≤ seedMix σ f₀ 0 0 t z :=
  integral_nonneg fun x' => mul_nonneg (hf₀.nonneg x') (kernD_zero_zero_pos hσ t z x').le

/-- Gaussian upper bound for the mass, locally uniformly in `t`. -/
lemma seedMix_le_exp (T : ℝ) : ∃ C c : ℝ, 0 < c ∧ ∀ t, |t| ≤ T → ∀ z,
    seedMix σ f₀ 0 0 t z ≤ C * Real.exp (-c * z ^ 2) := by
  set S₁ := σ * Real.sqrt (1 + T ^ 2) with hS₁
  have hS₁pos : 0 < S₁ := by positivity
  set A := R + T * R with hA
  refine ⟨(Real.sqrt (2 * π) * σ)⁻¹ * Real.exp (A ^ 2 / (2 * S₁ ^ 2)), 1 / (4 * S₁ ^ 2),
    by positivity, fun t ht z => ?_⟩
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  set B := (Real.sqrt (2 * π) * σ)⁻¹ * Real.exp (A ^ 2 / (2 * S₁ ^ 2)) *
    Real.exp (-(1 / (4 * S₁ ^ 2)) * z ^ 2) with hB
  have hpt : ∀ x' : ℝ × ℝ, |x'.1| ≤ R → |x'.2| ≤ R → kernD σ 0 0 t z x' ≤ B := by
    intro x' h1 h2
    rw [kernD_zero_zero hσ]
    refine (gauss1_le_of_le hσ (le_mul_sqrt_one_add_sq hσ t)
      (mul_sqrt_one_add_sq_le hσ ht) _).trans ?_
    rw [hB, mul_assoc, ← Real.exp_add]
    gcongr
    have ha : |x'.1 + t * x'.2| ≤ A := by
      calc |x'.1 + t * x'.2| ≤ |x'.1| + |t| * |x'.2| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ R + T * R := by gcongr
    have ha2 := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
    set u := z - x'.1 - t * x'.2 with hu
    have hz : z ^ 2 ≤ 2 * u ^ 2 + 2 * A ^ 2 := by
      nlinarith [sq_nonneg (u - (x'.1 + t * x'.2))]
    have key : A ^ 2 / (2 * S₁ ^ 2) + -(1 / (4 * S₁ ^ 2)) * z ^ 2 - (-(u ^ 2) / (2 * S₁ ^ 2)) =
        (2 * A ^ 2 + 2 * u ^ 2 - z ^ 2) / (4 * S₁ ^ 2) := by
      field_simp
      ring
    have : 0 ≤ (2 * A ^ 2 + 2 * u ^ 2 - z ^ 2) / (4 * S₁ ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  calc seedMix σ f₀ 0 0 t z = ∫ x', f₀ x' * kernD σ 0 0 t z x' := rfl
    _ ≤ ∫ x', f₀ x' * B :=
        integral_mono (hf₀.integrable_mul_kernD hσ (by norm_num) 0 t z)
          (hf₀.integrable.mul_const B)
          (fun x' => hf₀.mul_le_mul_of_box (g := fun x' => kernD σ 0 0 t z x') (h := fun _ => B)
            hpt x')
    _ = B := by rw [integral_mul_const, hf₀.integral_eq_one, one_mul]
    _ = _ := by rw [hB, mul_assoc]

/-- Gaussian lower bound for the mass, locally uniformly in `t`. -/
lemma exp_le_seedMix (T : ℝ) : ∃ C : ℝ, ∀ t, |t| ≤ T → ∀ z,
    Real.exp (-C * (1 + z ^ 2)) ≤ seedMix σ f₀ 0 0 t z := by
  set S₁ := σ * Real.sqrt (1 + T ^ 2) with hS₁
  have hS₁pos : 0 < S₁ := by positivity
  set A := R + T * R with hA
  set c₀ := (Real.sqrt (2 * π) * S₁)⁻¹ with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  refine ⟨|Real.log c₀| + (A ^ 2 + 1) / σ ^ 2, fun t ht z => ?_⟩
  have hT : 0 ≤ T := (abs_nonneg t).trans ht
  set B := c₀ * Real.exp (-(z ^ 2 + A ^ 2) / σ ^ 2) with hB
  have hpt : ∀ x' : ℝ × ℝ, |x'.1| ≤ R → |x'.2| ≤ R → B ≤ kernD σ 0 0 t z x' := by
    intro x' h1 h2
    rw [kernD_zero_zero hσ]
    refine le_trans ?_ (le_gauss1_of_le hσ (le_mul_sqrt_one_add_sq hσ t)
      (mul_sqrt_one_add_sq_le hσ ht) _)
    rw [hB]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc₀pos.le
    have ha : |x'.1 + t * x'.2| ≤ A := by
      calc |x'.1 + t * x'.2| ≤ |x'.1| + |t| * |x'.2| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ R + T * R := by gcongr
    have ha2 := sq_le_sq' (abs_le.1 ha).1 (abs_le.1 ha).2
    set u := z - x'.1 - t * x'.2 with hu
    have hz : u ^ 2 ≤ 2 * z ^ 2 + 2 * A ^ 2 := by
      nlinarith [sq_nonneg (z + (x'.1 + t * x'.2))]
    have key : -(u ^ 2) / (2 * σ ^ 2) - (-(z ^ 2 + A ^ 2) / σ ^ 2) =
        (2 * z ^ 2 + 2 * A ^ 2 - u ^ 2) / (2 * σ ^ 2) := by
      field_simp
      ring
    have : 0 ≤ (2 * z ^ 2 + 2 * A ^ 2 - u ^ 2) / (2 * σ ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hlow : Real.exp (-(|Real.log c₀| + (A ^ 2 + 1) / σ ^ 2) * (1 + z ^ 2)) ≤ B := by
    have e : B = Real.exp (Real.log c₀ + -(z ^ 2 + A ^ 2) / σ ^ 2) := by
      rw [Real.exp_add, Real.exp_log hc₀pos]
    rw [e]
    apply Real.exp_le_exp.2
    have hw : 0 < 1 / σ ^ 2 := by positivity
    have e1 : -(z ^ 2 + A ^ 2) / σ ^ 2 = -(z ^ 2 + A ^ 2) * (1 / σ ^ 2) := by ring
    have e2 : (A ^ 2 + 1) / σ ^ 2 = (A ^ 2 + 1) * (1 / σ ^ 2) := by ring
    rw [e1, e2]
    nlinarith [neg_abs_le (Real.log c₀), abs_nonneg (Real.log c₀), sq_nonneg z, sq_nonneg A,
      mul_nonneg (mul_nonneg (sq_nonneg A) (sq_nonneg z)) hw.le,
      mul_nonneg (abs_nonneg (Real.log c₀)) (sq_nonneg z)]
  calc Real.exp (-(|Real.log c₀| + (A ^ 2 + 1) / σ ^ 2) * (1 + z ^ 2)) ≤ B := hlow
    _ = ∫ x', f₀ x' * B := by rw [integral_mul_const, hf₀.integral_eq_one, one_mul]
    _ ≤ ∫ x', f₀ x' * kernD σ 0 0 t z x' :=
        integral_mono (hf₀.integrable.mul_const B)
          (hf₀.integrable_mul_kernD hσ (by norm_num) 0 t z)
          (fun x' => hf₀.mul_le_mul_of_box (g := fun _ => B) (h := fun x' => kernD σ 0 0 t z x')
            hpt x')
    _ = seedMix σ f₀ 0 0 t z := rfl

lemma seedMix_zero_zero_pos (t z : ℝ) : 0 < seedMix σ f₀ 0 0 t z := by
  obtain ⟨C, hC⟩ := hf₀.exp_le_seedMix hσ |t|
  exact (Real.exp_pos _).trans_le (hC t le_rfl z)

/-- Ratio bound for a single kernel mixture. -/
lemma exists_abs_seedMix_le_aux {i : ℕ} (hi : i ≤ 3) (k : ℕ) (T : ℝ) :
    ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧ ∀ t, |t| ≤ T → ∀ z,
      |seedMix σ f₀ i k t z| ≤ C * (1 + |z|) ^ n * seedMix σ f₀ 0 0 t z := by
  obtain ⟨C, n, hC⟩ := abs_kernD_le hσ hi k R T
  refine ⟨max C 0, n, le_max_right _ _, fun t ht z => ?_⟩
  have hpt : ∀ x' : ℝ × ℝ, |x'.1| ≤ R → |x'.2| ≤ R →
      |kernD σ i k t z x'| ≤ max C 0 * (1 + |z|) ^ n * kernD σ 0 0 t z x' := by
    intro x' h1 h2
    refine (hC t z x' ht h1 h2).trans ?_
    have := (kernD_zero_zero_pos hσ t z x').le
    gcongr
    exact le_max_left _ _
  have hint := (hf₀.integrable_mul_kernD hσ (i := 0) (by norm_num) 0 t z).const_mul
    (max C 0 * (1 + |z|) ^ n)
  have h := norm_integral_le_of_norm_le (f := fun x' => f₀ x' * kernD σ i k t z x') hint
    (Eventually.of_forall fun x' => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf₀.nonneg x')]
      have := hf₀.mul_le_mul_of_box (g := fun x' => |kernD σ i k t z x'|)
        (h := fun x' => max C 0 * (1 + |z|) ^ n * kernD σ 0 0 t z x') hpt x'
      linarith)
  rw [Real.norm_eq_abs, integral_const_mul] at h
  exact h

/-- Ratio bounds for all mixtures with `i ≤ 3`, `k ≤ K`, with common constants. -/
lemma exists_abs_seedMix_le (K : ℕ) (T : ℝ) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ i ≤ 3, ∀ k ≤ K, ∀ t, |t| ≤ T → ∀ z,
      |seedMix σ f₀ i k t z| ≤ C * (1 + |z|) ^ N * seedMix σ f₀ 0 0 t z := by
  have h : ∀ i k : ℕ, ∃ C : ℝ, ∃ n : ℕ, 0 ≤ C ∧ (i ≤ 3 → ∀ t, |t| ≤ T → ∀ z,
      |seedMix σ f₀ i k t z| ≤ C * (1 + |z|) ^ n * seedMix σ f₀ 0 0 t z) := by
    intro i k
    by_cases hi : i ≤ 3
    · obtain ⟨C, n, hC0, hC⟩ := hf₀.exists_abs_seedMix_le_aux hσ hi k T
      exact ⟨C, n, hC0, fun _ => hC⟩
    · exact ⟨0, 0, le_rfl, fun h => absurd h hi⟩
  choose C n hC0 hC using h
  refine ⟨∑ i ∈ Finset.range 4, ∑ k ∈ Finset.range (K + 1), C i k,
    ∑ i ∈ Finset.range 4, ∑ k ∈ Finset.range (K + 1), n i k,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hC0 i k,
    fun i hi k hk t ht z => ?_⟩
  have hi' : i ∈ Finset.range 4 := Finset.mem_range.2 (by omega)
  have hk' : k ∈ Finset.range (K + 1) := Finset.mem_range.2 (by omega)
  have hCle : C i k ≤ ∑ i ∈ Finset.range 4, ∑ k ∈ Finset.range (K + 1), C i k :=
    (Finset.single_le_sum (fun k _ => hC0 i k) hk').trans
      (Finset.single_le_sum (f := fun i => ∑ k ∈ Finset.range (K + 1), C i k)
        (fun i _ => Finset.sum_nonneg fun k _ => hC0 i k) hi')
  have hnle : n i k ≤ ∑ i ∈ Finset.range 4, ∑ k ∈ Finset.range (K + 1), n i k :=
    (Finset.single_le_sum (fun k _ => Nat.zero_le (n i k)) hk').trans
      (Finset.single_le_sum (f := fun i => ∑ k ∈ Finset.range (K + 1), n i k)
        (fun i _ => Nat.zero_le _) hi')
  have hP := hf₀.seedMix_zero_zero_nonneg hσ t z
  have h1 : (1 : ℝ) ≤ 1 + |z| := le_add_of_nonneg_right (abs_nonneg z)
  have hS : 0 ≤ ∑ i ∈ Finset.range 4, ∑ k ∈ Finset.range (K + 1), C i k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hC0 i k
  refine (hC i k hi t ht z).trans ?_
  gcongr

/-- All bounds needed for good families and section data, with common constants. -/
lemma seedMix_bounds (T : ℝ) :
    ∃ C c : ℝ, ∃ N : ℕ, 0 < c ∧ ∀ t, |t| ≤ T → ∀ z,
      seedMix σ f₀ 0 0 t z ≤ C * Real.exp (-c * z ^ 2) ∧
      Real.exp (-C * (1 + z ^ 2)) ≤ seedMix σ f₀ 0 0 t z ∧
      ∀ i ≤ 3, ∀ k ≤ 2, |seedMix σ f₀ i k t z| ≤ C * (1 + |z|) ^ N * seedMix σ f₀ 0 0 t z := by
  obtain ⟨C₁, c, hc, h₁⟩ := hf₀.seedMix_le_exp hσ T
  obtain ⟨C₂, h₂⟩ := hf₀.exp_le_seedMix hσ T
  obtain ⟨C₃, N, hC₃, h₃⟩ := hf₀.exists_abs_seedMix_le hσ 2 T
  set M := max (max C₁ C₂) C₃
  have hM₁ : C₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM₂ : C₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM₃ : C₃ ≤ M := le_max_right _ _
  refine ⟨M, c, N, hc, fun t ht z => ⟨?_, ?_, ?_⟩⟩
  · exact (h₁ t ht z).trans (mul_le_mul_of_nonneg_right hM₁ (Real.exp_pos _).le)
  · refine le_trans (Real.exp_le_exp.2 ?_) (h₂ t ht z)
    nlinarith [sq_nonneg z]
  · intro i hi k hk
    refine (h₃ i hi k hk t ht z).trans ?_
    have hP := hf₀.seedMix_zero_zero_nonneg hσ t z
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM₃ (by positivity)) hP

end IsSeed

end BNT
