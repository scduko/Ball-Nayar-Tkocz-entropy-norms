/-
# Analytic helpers for section data

Polynomial bounds, integrability against `p ^ q`, and derivative formulas for the section
quantities `m = P₁/p`, `M = P₂ - P₁²/p`, `a = -p'/p`, `B = -M'/p` of `SectionData`.
-/
import BNT.EntropyCalculus

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- `f` is bounded by a polynomial in `|z|`. -/
def PolyBd (f : ℝ → ℝ) : Prop := ∃ A : ℝ, ∃ N : ℕ, ∀ z, |f z| ≤ A * (1 + |z|) ^ N

namespace PolyBd

variable {f g : ℝ → ℝ}

lemma const (c : ℝ) : PolyBd (fun _ => c) := ⟨|c|, 0, fun _ => by simp⟩

lemma congr (hf : PolyBd f) (h : ∀ z, f z = g z) : PolyBd g := by
  obtain ⟨A, N, hA⟩ := hf
  exact ⟨A, N, fun z => h z ▸ hA z⟩

lemma neg (hf : PolyBd f) : PolyBd (fun z => -f z) := by
  obtain ⟨A, N, hA⟩ := hf
  exact ⟨A, N, fun z => by simpa using hA z⟩

lemma add (hf : PolyBd f) (hg : PolyBd g) : PolyBd (fun z => f z + g z) := by
  obtain ⟨A, N, hA⟩ := hf
  obtain ⟨B, M, hB⟩ := hg
  refine ⟨A + B, N + M, fun z => ?_⟩
  have h1 : 1 ≤ 1 + |z| := by linarith [abs_nonneg z]
  have hA' := hA z
  have hB' := hB z
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hA') (by positivity)
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hB') (by positivity)
  calc |f z + g z| ≤ |f z| + |g z| := abs_add_le _ _
    _ ≤ A * (1 + |z|) ^ N + B * (1 + |z|) ^ M := add_le_add hA' hB'
    _ ≤ A * (1 + |z|) ^ (N + M) + B * (1 + |z|) ^ (N + M) :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_add_right N M)) hA0)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_add_left M N)) hB0)
    _ = (A + B) * (1 + |z|) ^ (N + M) := by ring

lemma sub (hf : PolyBd f) (hg : PolyBd g) : PolyBd (fun z => f z - g z) :=
  (hf.add hg.neg).congr fun z => by ring

lemma mul (hf : PolyBd f) (hg : PolyBd g) : PolyBd (fun z => f z * g z) := by
  obtain ⟨A, N, hA⟩ := hf
  obtain ⟨B, M, hB⟩ := hg
  refine ⟨A * B, N + M, fun z => ?_⟩
  have hA' := hA z
  have hB' := hB z
  rw [abs_mul]
  calc |f z| * |g z| ≤ (A * (1 + |z|) ^ N) * (B * (1 + |z|) ^ M) :=
        mul_le_mul hA' hB' (abs_nonneg _) ((abs_nonneg _).trans hA')
    _ = A * B * (1 + |z|) ^ (N + M) := by ring

lemma const_mul (c : ℝ) (hf : PolyBd f) : PolyBd (fun z => c * f z) := (const c).mul hf

lemma pow (hf : PolyBd f) (n : ℕ) : PolyBd (fun z => f z ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => exact (ih.mul hf).congr fun z => by ring

end PolyBd

lemma iteratedDeriv_two' (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

lemma hasDerivAt_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℝ) :
    HasDerivAt f (deriv f z) z :=
  ((hf.differentiable (by norm_num)) z).hasDerivAt

lemma hasDerivAt_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) z) z := by
  have h := hf.differentiable_iteratedDeriv 1 (by norm_num)
  rw [iteratedDeriv_one] at h
  exact (h z).hasDerivAt

lemma continuous_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv f) := by
  have h := hf.continuous_iteratedDeriv 1 (by norm_num)
  rwa [iteratedDeriv_one] at h

lemma continuous_deriv_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv (deriv f)) := by
  have h := hf.continuous_iteratedDeriv 2 le_rfl
  rwa [iteratedDeriv_two'] at h

namespace SectionData

variable {p P₁ P₂ : ℝ → ℝ}

lemma continuous_p (hS : SectionData p P₁ P₂) : Continuous p := hS.contDiff_p.continuous

lemma hasDerivAt_p (hS : SectionData p P₁ P₂) (z : ℝ) : HasDerivAt p (deriv p z) z :=
  hasDerivAt_of_contDiff_two hS.contDiff_p z

lemma hasDerivAt_P₁ (hS : SectionData p P₁ P₂) (z : ℝ) : HasDerivAt P₁ (deriv P₁ z) z :=
  hasDerivAt_of_contDiff_two hS.contDiff_P₁ z

lemma hasDerivAt_P₂ (hS : SectionData p P₁ P₂) (z : ℝ) : HasDerivAt P₂ (deriv P₂ z) z :=
  hasDerivAt_of_contDiff_two hS.contDiff_P₂ z

/-- The Gaussian upper bound and the polynomial bounds, with a positive constant. -/
lemma bounds' (hS : SectionData p P₁ P₂) : ∃ C c : ℝ, ∃ k : ℕ, 0 < C ∧ 0 < c ∧ ∀ z,
    p z ≤ C * Real.exp (-c * z ^ 2) ∧ Real.exp (-C * (1 + z ^ 2)) ≤ p z ∧
    ∀ i ≤ 2, |iteratedDeriv i p z| ≤ C * (1 + |z|) ^ k * p z ∧
      |iteratedDeriv i P₁ z| ≤ C * (1 + |z|) ^ k * p z ∧
      |iteratedDeriv i P₂ z| ≤ C * (1 + |z|) ^ k * p z := by
  obtain ⟨C, c, k, hc, hb⟩ := hS.bounds
  refine ⟨C, c, k, ?_, hc, hb⟩
  by_contra hC
  have h1 := (hb 0).1
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (Real.exp_pos (-c * 0 ^ 2)).le
  linarith [hS.pos 0]

lemma polyBd_div_of_le (hS : SectionData p P₁ P₂) {f : ℝ → ℝ} {C : ℝ} {k : ℕ}
    (hf : ∀ z, |f z| ≤ C * (1 + |z|) ^ k * p z) : PolyBd (fun z => f z / p z) :=
  ⟨C, k, fun z => by
    rw [abs_div, abs_of_pos (hS.pos z), div_le_iff₀ (hS.pos z)]
    exact hf z⟩

lemma polyBd_iter (hS : SectionData p P₁ P₂) {i : ℕ} (hi : i ≤ 2) :
    PolyBd (fun z => iteratedDeriv i p z / p z) ∧ PolyBd (fun z => iteratedDeriv i P₁ z / p z) ∧
      PolyBd (fun z => iteratedDeriv i P₂ z / p z) := by
  obtain ⟨C, c, k, -, -, hb⟩ := hS.bounds'
  exact ⟨hS.polyBd_div_of_le fun z => ((hb z).2.2 i hi).1,
    hS.polyBd_div_of_le fun z => ((hb z).2.2 i hi).2.1,
    hS.polyBd_div_of_le fun z => ((hb z).2.2 i hi).2.2⟩

lemma polyBd_P₁ (hS : SectionData p P₁ P₂) : PolyBd (fun z => P₁ z / p z) := by
  simpa using (hS.polyBd_iter (i := 0) (by norm_num)).2.1

lemma polyBd_P₂ (hS : SectionData p P₁ P₂) : PolyBd (fun z => P₂ z / p z) := by
  simpa using (hS.polyBd_iter (i := 0) (by norm_num)).2.2

lemma polyBd_dp (hS : SectionData p P₁ P₂) : PolyBd (fun z => deriv p z / p z) := by
  simpa using (hS.polyBd_iter (i := 1) (by norm_num)).1

lemma polyBd_dP₁ (hS : SectionData p P₁ P₂) : PolyBd (fun z => deriv P₁ z / p z) := by
  simpa using (hS.polyBd_iter (i := 1) (by norm_num)).2.1

lemma polyBd_dP₂ (hS : SectionData p P₁ P₂) : PolyBd (fun z => deriv P₂ z / p z) := by
  simpa using (hS.polyBd_iter (i := 1) (by norm_num)).2.2

lemma polyBd_ddp (hS : SectionData p P₁ P₂) : PolyBd (fun z => deriv (deriv p) z / p z) := by
  simpa [iteratedDeriv_two'] using (hS.polyBd_iter (i := 2) le_rfl).1

lemma polyBd_ddP₁ (hS : SectionData p P₁ P₂) :
    PolyBd (fun z => deriv (deriv P₁) z / p z) := by
  simpa [iteratedDeriv_two'] using (hS.polyBd_iter (i := 2) le_rfl).2.1

lemma polyBd_ddP₂ (hS : SectionData p P₁ P₂) :
    PolyBd (fun z => deriv (deriv P₂) z / p z) := by
  simpa [iteratedDeriv_two'] using (hS.polyBd_iter (i := 2) le_rfl).2.2

lemma polyBd_log (hS : SectionData p P₁ P₂) : PolyBd (fun z => Real.log (p z)) := by
  obtain ⟨C, c, k, hC, hc, hb⟩ := hS.bounds'
  refine ⟨C + |Real.log C|, 2, fun z => ?_⟩
  obtain ⟨h1, h2, -⟩ := hb z
  have hP := hS.pos z
  have hup : Real.log (p z) ≤ Real.log C := by
    calc Real.log (p z) ≤ Real.log (C * Real.exp (-c * z ^ 2)) := Real.log_le_log hP h1
      _ = Real.log C + -c * z ^ 2 := by
        rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ Real.log C := by nlinarith [sq_nonneg z]
  have hlow : -C * (1 + z ^ 2) ≤ Real.log (p z) := by
    calc -C * (1 + z ^ 2) = Real.log (Real.exp (-C * (1 + z ^ 2))) := (Real.log_exp _).symm
      _ ≤ Real.log (p z) := Real.log_le_log (Real.exp_pos _) h2
  have hz1 : 1 ≤ (1 + |z|) ^ 2 := by nlinarith [abs_nonneg z]
  have hz2 : 1 + z ^ 2 ≤ (1 + |z|) ^ 2 := by nlinarith [abs_nonneg z, sq_abs z]
  have hX : 0 ≤ (1 + |z|) ^ 2 := by positivity
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hz2 hC.le,
      mul_nonneg (abs_nonneg (Real.log C)) hX]
  · nlinarith [mul_le_mul_of_nonneg_left hz1 (abs_nonneg (Real.log C)), mul_nonneg hC.le hX,
      le_abs_self (Real.log C)]

/-- A polynomially bounded measurable function times `p ^ q` is integrable. -/
lemma integrable_rpow_mul (hS : SectionData p P₁ P₂) {q : ℝ} (hq : 0 < q) {f : ℝ → ℝ}
    (hf : PolyBd f) (hm : Measurable f) : Integrable (fun z => p z ^ q * f z) := by
  obtain ⟨C, c, k, hC, hc, hb⟩ := hS.bounds'
  obtain ⟨A, N, hA⟩ := hf
  have hmeas : AEStronglyMeasurable (fun z => p z ^ q * f z) volume :=
    ((hS.continuous_p.rpow_const fun _ => Or.inr hq.le).measurable.mul hm).aestronglyMeasurable
  refine ((integrable_one_add_abs_pow_mul_exp N (mul_pos hc hq)).const_mul (C ^ q * A)).mono'
    hmeas (Filter.Eventually.of_forall fun z => ?_)
  have hP := hS.pos z
  have hpq : p z ^ q ≤ C ^ q * Real.exp (-(c * q) * z ^ 2) := by
    calc p z ^ q ≤ (C * Real.exp (-c * z ^ 2)) ^ q := Real.rpow_le_rpow hP.le (hb z).1 hq.le
      _ = C ^ q * Real.exp (-(c * q) * z ^ 2) := by
        rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2
        ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hP q)]
  calc p z ^ q * |f z| ≤ (C ^ q * Real.exp (-(c * q) * z ^ 2)) * (A * (1 + |z|) ^ N) :=
        mul_le_mul hpq (hA z) (abs_nonneg _) (by positivity)
    _ = C ^ q * A * ((1 + |z|) ^ N * Real.exp (-(c * q) * z ^ 2)) := by ring

/-- A polynomially bounded measurable function times `p` is integrable. -/
lemma integrable_mul (hS : SectionData p P₁ P₂) {f : ℝ → ℝ} (hf : PolyBd f)
    (hm : Measurable f) : Integrable (fun z => p z * f z) := by
  simpa using hS.integrable_rpow_mul one_pos hf hm

/-! ### Derivative formulas -/

lemma hasDerivAt_rpow (hS : SectionData p P₁ P₂) (q z : ℝ) :
    HasDerivAt (fun z => p z ^ q) (p z ^ q * (q * (deriv p z / p z))) z := by
  have h := (hS.hasDerivAt_p z).rpow_const (p := q) (Or.inl (hS.pos z).ne')
  convert h using 1
  have hp := (hS.pos z).ne'
  rw [Real.rpow_sub_one hp]
  ring

lemma hasDerivAt_condMean (hS : SectionData p P₁ P₂) (z : ℝ) :
    HasDerivAt (condMean p P₁) (deriv P₁ z / p z - P₁ z / p z * (deriv p z / p z)) z := by
  have h : HasDerivAt (fun y => P₁ y / p y) _ z :=
    (hS.hasDerivAt_P₁ z).div (hS.hasDerivAt_p z) (hS.pos z).ne'
  unfold condMean
  refine h.congr_deriv ?_
  have hp := (hS.pos z).ne'
  field_simp

lemma deriv_condMean (hS : SectionData p P₁ P₂) (z : ℝ) :
    deriv (condMean p P₁) z = deriv P₁ z / p z - P₁ z / p z * (deriv p z / p z) :=
  (hS.hasDerivAt_condMean z).deriv

lemma hasDerivAt_centMoment (hS : SectionData p P₁ P₂) (z : ℝ) :
    HasDerivAt (centMoment p P₁ P₂)
      (deriv P₂ z - (2 * (P₁ z / p z) * deriv P₁ z - (P₁ z / p z) ^ 2 * deriv p z)) z := by
  have h : HasDerivAt (fun y => P₂ y - P₁ y ^ 2 / p y) _ z := (hS.hasDerivAt_P₂ z).sub
    (((hS.hasDerivAt_P₁ z).pow 2).div (hS.hasDerivAt_p z) (hS.pos z).ne')
  unfold centMoment
  refine h.congr_deriv ?_
  have hp := (hS.pos z).ne'
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma momSlope_eq (hS : SectionData p P₁ P₂) (z : ℝ) :
    momSlope p P₁ P₂ z = -(deriv P₂ z / p z) + 2 * (P₁ z / p z) * (deriv P₁ z / p z) -
      (P₁ z / p z) ^ 2 * (deriv p z / p z) := by
  rw [momSlope, (hS.hasDerivAt_centMoment z).deriv]
  have hp := (hS.pos z).ne'
  field_simp
  ring

lemma logSlope_eq (z : ℝ) : logSlope p z = -(deriv p z / p z) := neg_div _ _

lemma continuous_deriv_condMean (hS : SectionData p P₁ P₂) :
    Continuous (deriv (condMean p P₁)) := by
  have hp := hS.continuous_p
  have hdp := continuous_deriv_of_contDiff_two hS.contDiff_p
  have hP₁ := hS.contDiff_P₁.continuous
  have hdP₁ := continuous_deriv_of_contDiff_two hS.contDiff_P₁
  have hne : ∀ z, p z ≠ 0 := fun z => (hS.pos z).ne'
  have : Continuous (fun z => deriv P₁ z / p z - P₁ z / p z * (deriv p z / p z)) :=
    (hdP₁.div hp hne).sub ((hP₁.div hp hne).mul (hdp.div hp hne))
  exact this.congr fun z => (hS.deriv_condMean z).symm

lemma polyBd_condMean (hS : SectionData p P₁ P₂) : PolyBd (condMean p P₁) := hS.polyBd_P₁

lemma polyBd_deriv_condMean (hS : SectionData p P₁ P₂) : PolyBd (deriv (condMean p P₁)) :=
  (hS.polyBd_dP₁.sub (hS.polyBd_P₁.mul hS.polyBd_dp)).congr fun z => (hS.deriv_condMean z).symm

lemma polyBd_logSlope (hS : SectionData p P₁ P₂) : PolyBd (logSlope p) :=
  hS.polyBd_dp.neg.congr fun z => (logSlope_eq z).symm

lemma polyBd_momSlope (hS : SectionData p P₁ P₂) : PolyBd (momSlope p P₁ P₂) :=
  ((hS.polyBd_dP₂.neg.add ((hS.polyBd_P₁.const_mul 2).mul hS.polyBd_dP₁)).sub
    ((hS.polyBd_P₁.pow 2).mul hS.polyBd_dp)).congr fun z => (hS.momSlope_eq z).symm

lemma measurable_p (hS : SectionData p P₁ P₂) : Measurable p := hS.continuous_p.measurable

lemma measurable_P₁ (hS : SectionData p P₁ P₂) : Measurable P₁ :=
  hS.contDiff_P₁.continuous.measurable

lemma measurable_P₂ (hS : SectionData p P₁ P₂) : Measurable P₂ :=
  hS.contDiff_P₂.continuous.measurable

lemma measurable_logSlope (hS : SectionData p P₁ P₂) : Measurable (logSlope p) := by
  have hp := hS.measurable_p
  unfold logSlope
  fun_prop

lemma measurable_momSlope (hS : SectionData p P₁ P₂) : Measurable (momSlope p P₁ P₂) := by
  have hp := hS.measurable_p
  unfold momSlope
  fun_prop

lemma measurable_condMean (hS : SectionData p P₁ P₂) : Measurable (condMean p P₁) := by
  have hp := hS.measurable_p
  have hP₁ := hS.measurable_P₁
  unfold condMean
  fun_prop

end SectionData

end BNT
