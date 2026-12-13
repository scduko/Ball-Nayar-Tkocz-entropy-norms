/-
# Lemma 3.1 in the paper's form: basic facts

Elementary consequences of the hypotheses `Hyp p m` of Lemma 3.1: regularity, monotonicity and
positivity of `a = -p'/p`, of the average drop `L` and of `L' = a - L/r` (the relations (3.1) of
the paper), the weight `w = p^q / ∫ p^q` and its exponential decay, the secant slope
`k(r) = m(r)/r`, and polynomial growth on `(0, ∞)` of all the quantities involved.
-/
import BNT.WeightedVariance.Equality.Defs
import BNT.LogConcave1D
import BNT.VarGap

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace BNT

namespace Lemma31

/-- At most polynomial growth on `(0, ∞)`. -/
def PG (f : ℝ → ℝ) : Prop := ∃ (C : ℝ) (n : ℕ), ∀ r, 0 < r → |f r| ≤ C * (1 + r) ^ n

namespace PG

variable {f g : ℝ → ℝ}

lemma const (c : ℝ) : PG (fun _ => c) := ⟨|c|, 0, fun _ _ => by simp⟩

lemma id : PG (fun r => r) :=
  ⟨1, 1, fun r hr => by rw [abs_of_pos hr]; linarith⟩

lemma congr (hf : PG f) (h : ∀ r, 0 < r → f r = g r) : PG g := by
  obtain ⟨A, N, hA⟩ := hf
  exact ⟨A, N, fun r hr => h r hr ▸ hA r hr⟩

lemma of_abs_le (hf : PG f) (h : ∀ r, 0 < r → |g r| ≤ |f r|) : PG g := by
  obtain ⟨A, N, hA⟩ := hf
  exact ⟨A, N, fun r hr => (h r hr).trans (hA r hr)⟩

lemma neg (hf : PG f) : PG (fun r => -f r) := by
  obtain ⟨A, N, hA⟩ := hf
  exact ⟨A, N, fun r hr => by simpa using hA r hr⟩

lemma add (hf : PG f) (hg : PG g) : PG (fun r => f r + g r) := by
  obtain ⟨A, N, hA⟩ := hf
  obtain ⟨B, M, hB⟩ := hg
  refine ⟨A + B, N + M, fun r hr => ?_⟩
  have h1 : 1 ≤ 1 + r := by linarith
  have hA' := hA r hr
  have hB' := hB r hr
  have hA0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hA') (by positivity)
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hB') (by positivity)
  calc |f r + g r| ≤ |f r| + |g r| := abs_add_le _ _
    _ ≤ A * (1 + r) ^ N + B * (1 + r) ^ M := add_le_add hA' hB'
    _ ≤ A * (1 + r) ^ (N + M) + B * (1 + r) ^ (N + M) :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_add_right N M)) hA0)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.le_add_left M N)) hB0)
    _ = (A + B) * (1 + r) ^ (N + M) := by ring

lemma sub (hf : PG f) (hg : PG g) : PG (fun r => f r - g r) :=
  (hf.add hg.neg).congr fun r _ => by ring

lemma mul (hf : PG f) (hg : PG g) : PG (fun r => f r * g r) := by
  obtain ⟨A, N, hA⟩ := hf
  obtain ⟨B, M, hB⟩ := hg
  refine ⟨A * B, N + M, fun r hr => ?_⟩
  have hA' := hA r hr
  have hB' := hB r hr
  rw [abs_mul]
  calc |f r| * |g r| ≤ (A * (1 + r) ^ N) * (B * (1 + r) ^ M) :=
        mul_le_mul hA' hB' (abs_nonneg _) ((abs_nonneg _).trans hA')
    _ = A * B * (1 + r) ^ (N + M) := by ring

lemma const_mul (c : ℝ) (hf : PG f) : PG (fun r => c * f r) := (const c).mul hf

lemma pow (hf : PG f) (n : ℕ) : PG (fun r => f r ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => exact (ih.mul hf).congr fun r _ => by ring

lemma of_polyGrowth (hf : PolyGrowth f) : PG f := by
  obtain ⟨A, N, hA⟩ := hf
  exact ⟨A, N, fun r hr => by simpa [abs_of_pos hr] using hA r⟩

end PG

/-- `(1 + r)^n e^{-c r}` is bounded on `[0, ∞)`. -/
lemma one_add_pow_mul_exp_le (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ n * Real.exp (-c * r) ≤ C := by
  refine ⟨Real.exp c * (n.factorial / c ^ n), by positivity, fun r hr => ?_⟩
  have hx : 0 ≤ c * (1 + r) := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hx n
  have hfac : (0 : ℝ) < n.factorial := by positivity
  rw [div_le_iff₀ hfac, mul_pow] at h1
  have h2 : (1 + r) ^ n ≤ Real.exp (c * (1 + r)) * (n.factorial / c ^ n) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  calc (1 + r) ^ n * Real.exp (-c * r)
      ≤ Real.exp (c * (1 + r)) * (n.factorial / c ^ n) * Real.exp (-c * r) := by gcongr
    _ = Real.exp c * (n.factorial / c ^ n) := by
        rw [mul_right_comm, ← Real.exp_add]
        congr 2
        ring

namespace Hyp

variable {p m : ℝ → ℝ} {q : ℝ}

section Density

variable (h : Hyp p m)
include h

lemma p_cont : Continuous p := h.p_smooth.continuous

lemma p_hasDerivAt (z : ℝ) : HasDerivAt p (deriv p z) z :=
  ((h.p_smooth.differentiable (by simp)) z).hasDerivAt

lemma dp_cont : Continuous (deriv p) := h.p_smooth.continuous_deriv (by simp)

lemma a_cont : Continuous (logSlope p) :=
  h.dp_cont.neg.div h.p_cont fun z => (h.p_pos z).ne'

lemma a_zero : logSlope p 0 = 0 := by
  have h0 := deriv_neg_of_even h.p_even 0
  rw [neg_zero] at h0
  have : deriv p 0 = 0 := by linarith
  simp [logSlope, this]

lemma concaveOn_log : ConcaveOn ℝ univ (fun z => Real.log (p z)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hb1 : b ≤ 1 := by linarith
  have h' := h.p_logConcave.2 x y b hb hb1
  have ha' : 1 - b = a := by linarith
  rw [ha'] at h'
  have hpos : 0 < p x ^ a * p y ^ b :=
    mul_pos (Real.rpow_pos_of_pos (h.p_pos x) _) (Real.rpow_pos_of_pos (h.p_pos y) _)
  have hl := Real.log_le_log hpos h'
  rw [Real.log_mul (Real.rpow_pos_of_pos (h.p_pos x) _).ne'
    (Real.rpow_pos_of_pos (h.p_pos y) _).ne',
    Real.log_rpow (h.p_pos x), Real.log_rpow (h.p_pos y)] at hl
  simpa [smul_eq_mul] using hl

/-- `a = -p'/p` is nondecreasing, by log-concavity of `p`. -/
lemma a_mono : Monotone (logSlope p) := by
  have hd : ∀ z, HasDerivAt (fun z => Real.log (p z)) (deriv p z / p z) z :=
    fun z => (h.p_hasDerivAt z).log (h.p_pos z).ne'
  have hanti := h.concaveOn_log.antitoneOn_deriv (fun z _ => (hd z).differentiableAt)
  intro x y hxy
  have := hanti (mem_univ x) (mem_univ y) hxy
  rw [(hd x).deriv, (hd y).deriv] at this
  simp only [logSlope, neg_div]
  linarith

lemma a_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ logSlope p r := by
  rw [← h.a_zero]
  exact h.a_mono hr

lemma a_contOn : ContinuousOn (logSlope p) (Ici 0) := h.a_cont.continuousOn

lemma a_monoOn : MonotoneOn (logSlope p) (Ici 0) := h.a_mono.monotoneOn _

/-! ### The average drop `L` and `L' = a - L/r` -/

/-- `L' = a - L/r` on `(0, ∞)`. -/
lemma L_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (avgDrop (logSlope p)) (dropDeriv p r) r :=
  avgDrop_hasDerivAt h.a_contOn hr

lemma L_contOn : ContinuousOn (avgDrop (logSlope p)) (Ici 0) :=
  avgDrop_continuousOn h.a_contOn (fun _ hr => h.a_nonneg hr) h.a_monoOn

lemma L_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ avgDrop (logSlope p) r :=
  (avgDrop_nonneg_le h.a_contOn (fun _ hr => h.a_nonneg hr) h.a_monoOn hr).1

/-- `L ≤ r a / 2`. -/
lemma L_le {r : ℝ} (hr : 0 ≤ r) : avgDrop (logSlope p) r ≤ r * logSlope p r / 2 :=
  (avgDrop_nonneg_le h.a_contOn (fun _ hr => h.a_nonneg hr) h.a_monoOn hr).2

/-- `L' ≥ a / 2`. -/
lemma dropDeriv_ge {r : ℝ} (hr : 0 < r) : logSlope p r / 2 ≤ dropDeriv p r :=
  avgDrop_deriv_ge h.a_contOn (fun _ hr => h.a_nonneg hr) h.a_monoOn hr

lemma dropDeriv_pos {r : ℝ} (hr : 0 < r) : 0 < dropDeriv p r :=
  (half_pos (h.a_pos r hr)).trans_le (h.dropDeriv_ge hr)

/-- `L` is strictly increasing on `[0, ∞)`. -/
lemma L_strictMonoOn : StrictMonoOn (avgDrop (logSlope p)) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) h.L_contOn fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(h.L_hasDerivAt hx).deriv]
  exact h.dropDeriv_pos hx

lemma L_pos {r : ℝ} (hr : 0 < r) : 0 < avgDrop (logSlope p) r := by
  have := h.L_strictMonoOn (mem_Ici.2 le_rfl) (mem_Ici.2 hr.le) hr
  rwa [avgDrop_zero] at this

lemma dropDeriv_contOn : ContinuousOn (dropDeriv p) (Ioi 0) :=
  (h.a_cont.continuousOn).sub
    ((h.L_contOn.mono Ioi_subset_Ici_self).div continuousOn_id fun _ hr => (mem_Ioi.1 hr).ne')

lemma measurable_L : Measurable (avgDrop (logSlope p)) := by
  have hc : Continuous fun r => ∫ s in (0 : ℝ)..r, s * logSlope p s :=
    intervalIntegral.continuous_primitive
      (fun a b => (continuous_id.mul h.a_cont).intervalIntegrable a b) 0
  exact hc.measurable.div measurable_id

lemma measurable_dropDeriv : Measurable (dropDeriv p) :=
  h.a_cont.measurable.sub (h.measurable_L.div measurable_id)

/-- `a / L' ≤ 2`. -/
lemma ratio_le {r : ℝ} (hr : 0 < r) : logSlope p r / dropDeriv p r ≤ 2 := by
  rw [div_le_iff₀ (h.dropDeriv_pos hr)]
  linarith [h.dropDeriv_ge hr]

lemma ratio_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ logSlope p r / dropDeriv p r :=
  div_nonneg (h.a_nonneg hr.le) (h.dropDeriv_pos hr).le

/-! ### Polynomial growth -/

lemma pg_a : PG (logSlope p) := PG.of_polyGrowth h.a_growth

lemma pg_L : PG (avgDrop (logSlope p)) := by
  refine ((PG.id.mul h.pg_a).const_mul (1 / 2)).of_abs_le fun r hr => ?_
  have h1 := h.L_nonneg hr.le
  have h2 := h.L_le hr.le
  have h3 : 0 ≤ 1 / 2 * (r * logSlope p r) := by
    have := mul_nonneg hr.le (h.a_nonneg hr.le)
    linarith
  rw [abs_of_nonneg h1, abs_of_nonneg h3]
  linarith

lemma pg_ratio : PG (fun r => logSlope p r / dropDeriv p r) :=
  (PG.const 2).of_abs_le fun _ hr => by
    rw [abs_of_nonneg (h.ratio_nonneg hr)]
    simpa using h.ratio_le hr

end Density

/-! ### The weight `w = p^q / ∫ p^q` -/

section Weight

variable (h : Hyp p m)
include h

lemma w_even (z : ℝ) : weight q p (-z) = weight q p z := by
  simp [weight, h.p_even]

variable (hq : 0 < q)
include hq

lemma rpow_integrable : Integrable (fun z => p z ^ q) :=
  h.p_logConcave.integrable_rpow h.p_even h.p_integrable hq

lemma I_pos : 0 < ∫ x, p x ^ q := by
  rw [integral_pos_iff_support_of_nonneg (fun z => (Real.rpow_pos_of_pos (h.p_pos z) q).le)
    (h.rpow_integrable hq)]
  have : Function.support (fun z => p z ^ q) = univ := by
    ext z
    simp [(Real.rpow_pos_of_pos (h.p_pos z) q).ne']
  rw [this]
  simp

lemma w_pos (z : ℝ) : 0 < weight q p z :=
  div_pos (Real.rpow_pos_of_pos (h.p_pos z) q) (h.I_pos hq)

lemma w_integral : ∫ z, weight q p z = 1 := by
  unfold weight
  rw [integral_div, div_self (h.I_pos hq).ne']

omit hq in
/-- `w' = -q a w`. -/
lemma w_hasDerivAt (z : ℝ) :
    HasDerivAt (weight q p) (-(q * logSlope p z * weight q p z)) z := by
  have h1 := ((h.p_hasDerivAt z).rpow_const (p := q) (Or.inl (h.p_pos z).ne')).div_const
    (∫ x, p x ^ q)
  refine h1.congr_deriv ?_
  have hp := (h.p_pos z).ne'
  simp only [logSlope, weight]
  rw [Real.rpow_sub_one hp]
  field_simp

omit hq in
lemma w_deriv (z : ℝ) : deriv (weight q p) z = -(q * logSlope p z * weight q p z) :=
  (h.w_hasDerivAt z).deriv

omit hq in
lemma w_cont : Continuous (weight q p) :=
  continuous_iff_continuousAt.2 fun z => (h.w_hasDerivAt z).continuousAt

/-- Exponential decay of the weight. -/
lemma w_exp_bound : ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ z, weight q p z ≤ A * Real.exp (-c * |z|) := by
  obtain ⟨A, c, hc, hA⟩ := h.p_logConcave.exists_exp_bound h.p_even h.p_integrable
  have hA0 : 0 < A := by
    have := hA 0
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact (h.p_pos 0).trans_le this
  have hI := h.I_pos hq
  refine ⟨A ^ q / ∫ x, p x ^ q, c * q, by positivity, by positivity, fun z => ?_⟩
  unfold weight
  rw [div_mul_eq_mul_div]
  gcongr
  calc p z ^ q ≤ (A * Real.exp (-c * |z|)) ^ q :=
        Real.rpow_le_rpow (h.p_pos z).le (hA z) hq.le
    _ = A ^ q * Real.exp (-(c * q) * |z|) := by
        rw [Real.mul_rpow hA0.le (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2
        ring

/-- The weight times a power of `1 + |z|` decays exponentially. -/
lemma w_poly_bound (n : ℕ) : ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
    ∀ z, weight q p z * (1 + |z|) ^ n ≤ D * Real.exp (-c * |z|) := by
  obtain ⟨A, c, hA, hc, hw⟩ := h.w_exp_bound hq
  obtain ⟨C, hC, hpe⟩ := one_add_pow_mul_exp_le n (half_pos hc)
  refine ⟨A * C, c / 2, by positivity, half_pos hc, fun z => ?_⟩
  have h3 := hpe |z| (abs_nonneg z)
  have he : Real.exp (-c * |z|) = Real.exp (-(c / 2) * |z|) * Real.exp (-(c / 2) * |z|) := by
    rw [← Real.exp_add]
    ring_nf
  calc weight q p z * (1 + |z|) ^ n ≤ (A * Real.exp (-c * |z|)) * (1 + |z|) ^ n := by
        gcongr
        exact hw z
    _ = A * ((1 + |z|) ^ n * Real.exp (-(c / 2) * |z|)) * Real.exp (-(c / 2) * |z|) := by
        rw [he]; ring
    _ ≤ A * C * Real.exp (-(c / 2) * |z|) := by gcongr

/-- The weight times a function of polynomial growth is integrable. -/
lemma integrable_w_mul {f : ℝ → ℝ} (hf : PolyGrowth f) (hm : Measurable f) :
    Integrable (fun z => weight q p z * f z) := by
  obtain ⟨B, n, hB⟩ := hf
  obtain ⟨D, c, hD, hc, hw⟩ := h.w_poly_bound hq n
  refine Integrable.mono' ((integrable_exp_neg_mul_abs hc).const_mul (B * D))
    ((h.w_cont.measurable.mul hm).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (h.w_pos hq z)]
  have h2 := hB z
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h2) (by positivity)
  have hw0 := (h.w_pos hq z).le
  calc weight q p z * |f z| ≤ weight q p z * (B * (1 + |z|) ^ n) := by gcongr
    _ = B * (weight q p z * (1 + |z|) ^ n) := by ring
    _ ≤ B * (D * Real.exp (-c * |z|)) := mul_le_mul_of_nonneg_left (hw z) hB0
    _ = B * D * Real.exp (-c * |z|) := by ring

/-- The weight times a function of polynomial growth on `(0, ∞)` decays exponentially. -/
lemma w_mul_bound {f : ℝ → ℝ} (hf : PG f) :
    ∃ D c : ℝ, 0 < c ∧ ∀ r, 0 < r → |weight q p r * f r| ≤ D * Real.exp (-c * r) := by
  obtain ⟨B, n, hB⟩ := hf
  obtain ⟨D, c, hD, hc, hw⟩ := h.w_poly_bound hq n
  refine ⟨B * D, c, hc, fun r hr => ?_⟩
  rw [abs_mul, abs_of_pos (h.w_pos hq r)]
  have h1 := hw r
  rw [abs_of_pos hr] at h1
  have h2 := hB r hr
  have hB0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h2) (by positivity)
  have hw0 := (h.w_pos hq r).le
  calc weight q p r * |f r| ≤ weight q p r * (B * (1 + r) ^ n) := by gcongr
    _ = B * (weight q p r * (1 + r) ^ n) := by ring
    _ ≤ B * (D * Real.exp (-c * r)) := mul_le_mul_of_nonneg_left h1 hB0
    _ = B * D * Real.exp (-c * r) := by ring

lemma integrableOn_w_mul {f : ℝ → ℝ} (hf : PG f) (hm : Measurable f) :
    IntegrableOn (fun r => weight q p r * f r) (Ioi 0) := by
  obtain ⟨D, c, hc, hD⟩ := h.w_mul_bound hq hf
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hc).const_mul D)
    ((h.w_cont.measurable.mul hm).aestronglyMeasurable) ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun r hr => hD r hr

lemma tendsto_w_mul {f : ℝ → ℝ} (hf : PG f) :
    Tendsto (fun r => weight q p r * f r) atTop (𝓝 0) := by
  obtain ⟨D, c, hc, hD⟩ := h.w_mul_bound hq hf
  have h1 : Tendsto (fun r : ℝ => D * Real.exp (-c * r)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hc)).const_mul D
    simpa [Function.comp_def] using this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact hD r hr

end Weight

/-! ### The function `m` and its secant slope -/

section Mean

variable (h : Hyp p m)
include h

lemma m_zero : m 0 = 0 := by
  have := h.m_odd 0
  rw [neg_zero] at this
  linarith

lemma m_cont : Continuous m := h.m_smooth.continuous

lemma m_hasDerivAt (z : ℝ) : HasDerivAt m (deriv m z) z :=
  ((h.m_smooth.differentiable (by simp)) z).hasDerivAt

lemma dm_cont : Continuous (deriv m) := h.m_smooth.continuous_deriv (by simp)

lemma dm_even (z : ℝ) : deriv m (-z) = deriv m z := deriv_neg_of_odd h.m_odd z

lemma secant_eq_dslope {r : ℝ} (hr : r ≠ 0) : secant m r = dslope m 0 r :=
  (dslope_zero_eq h.m_zero hr).symm

/-- `k' = d / r`. -/
lemma secant_hasDerivAt {r : ℝ} (hr : r ≠ 0) : HasDerivAt (secant m) (dev m r / r) r := by
  have h1 : HasDerivAt (fun t => m t / t) ((deriv m r * r - m r * 1) / r ^ 2) r :=
    (h.m_hasDerivAt r).div (hasDerivAt_id' r) hr
  have h2 : HasDerivAt (secant m) ((deriv m r * r - m r * 1) / r ^ 2) r := h1
  refine h2.congr_deriv ?_
  simp only [dev, secant]
  field_simp

lemma secant_contAt {r : ℝ} (hr : r ≠ 0) : ContinuousAt (secant m) r :=
  (h.secant_hasDerivAt hr).continuousAt

lemma secant_contOn : ContinuousOn (secant m) (Ioi 0) :=
  fun _ hr => (h.secant_contAt (ne_of_gt hr)).continuousWithinAt

lemma dslope_cont : Continuous (dslope m 0) := dslope_zero_continuous h.m_hasDerivAt

/-- `k(r) → m'(0)` as `r → 0⁺`. -/
lemma tendsto_secant_zero : Tendsto (secant m) (𝓝[>] 0) (𝓝 (deriv m 0)) := by
  have h1 : Tendsto (dslope m 0) (𝓝[>] 0) (𝓝 (dslope m 0 0)) :=
    (h.dslope_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [dslope_same] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (h.secant_eq_dslope (ne_of_gt hr)).symm

lemma dev_contOn : ContinuousOn (dev m) (Ioi 0) :=
  h.dm_cont.continuousOn.sub h.secant_contOn

lemma measurable_secant : Measurable (secant m) := h.m_cont.measurable.div measurable_id

lemma measurable_dev : Measurable (dev m) := h.dm_cont.measurable.sub h.measurable_secant

lemma pg_m : PG m := PG.of_polyGrowth h.m_growth

lemma pg_dm : PG (deriv m) := PG.of_polyGrowth h.m'_growth

/-- The secant slope grows at most polynomially, by the mean value inequality. -/
lemma pg_secant : PG (secant m) := by
  obtain ⟨C, n, hC⟩ := h.m'_growth
  refine ⟨C, n, fun r hr => ?_⟩
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (by positivity)
  have hb : ∀ x ∈ Icc (0 : ℝ) r, ‖deriv m x‖ ≤ C * (1 + r) ^ n := by
    intro x hx
    refine (hC x).trans ?_
    rw [abs_of_nonneg hx.1]
    gcongr
    · linarith [hx.1]
    · exact hx.2
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := m) (s := Icc 0 r)
    (fun x _ => (h.m_hasDerivAt x).differentiableAt) hb (convex_Icc 0 r)
    (left_mem_Icc.2 hr.le) (right_mem_Icc.2 hr.le)
  rw [h.m_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr] at this
  unfold secant
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  exact this

lemma pg_dev : PG (dev m) := h.pg_dm.sub h.pg_secant

end Mean

end Hyp

end Lemma31

end BNT
