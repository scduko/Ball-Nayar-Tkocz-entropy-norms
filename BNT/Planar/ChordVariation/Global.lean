/-
# The covariance identity for a chord body with a globally defined slope

With `A(t) = ∫ D_t^q` and `B(t) = ∫ D_t^q a` over `[-R, R]`, the change of variables to the upper
endpoint gives `∫ p_t^q = |K|^{-q} (A(t) + t B(t))`, and the symmetry identity gives
`(A + t B)' = (1 - q) B`. Hence `(log N_q)'(t) = B(t) / (A(t) + t B(t))` for small `|t|`, also for
`q = 1`, and differentiating once more at `t = 0` gives the covariance identity (8.3).
-/
import BNT.Planar.ChordVariation.Power

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace ChordVar

variable {R Λ : ℝ} {a g : ℝ → ℝ} {t t₀ q : ℝ}

/-- `A(t) = ∫ D_t^q` over `[-R, R]`. -/
noncomputable def powInt (g : ℝ → ℝ) (R q t : ℝ) : ℝ := ∫ x in (-R)..R, Dfun g t x ^ q

/-- `B(t) = ∫ D_t^q a` over `[-R, R]`; up to normalisation this is `J_t = ∫ p_t^q g_t'`. -/
noncomputable def slopeInt (a g : ℝ → ℝ) (R q t : ℝ) : ℝ :=
  ∫ x in (-R)..R, Dfun g t x ^ q * a x

namespace Setup

lemma intervalIntegrable_comp_Dfun (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) {Ψ w : ℝ → ℝ}
    {B W : ℝ} (hΨm : Measurable Ψ) (hΨb : ∀ u, 0 < u → u ≤ 4 * (g 0 + Λ * R) → |Ψ u| ≤ B)
    (hwm : Measurable w) (hwb : ∀ x, |w x| ≤ W) :
    IntervalIntegrable (fun x => Ψ (Dfun g t x) * w x) volume (-R) R := by
  refine h.intervalIntegrable_of_bdd (B := B * W)
    ((hΨm.comp (h.measurable_Dfun (by linarith))).mul hwm) fun x hx => ?_
  have hD := (h.Dfun_pos_iff ht).2 hx
  have h1 := hΨb _ hD ((le_abs_self _).trans (h.Dfun_le_bound ht hx.le))
  rw [abs_mul]
  exact mul_le_mul h1 (hwb x) (abs_nonneg _) ((abs_nonneg _).trans h1)

lemma intervalIntegrable_rpow_mul (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) (hq : 0 < q)
    {w : ℝ → ℝ} {W : ℝ} (hwm : Measurable w) (hwb : ∀ x, |w x| ≤ W) :
    IntervalIntegrable (fun x => Dfun g t x ^ q * w x) volume (-R) R :=
  h.intervalIntegrable_comp_Dfun ht (Ψ := fun u => u ^ q) (measurable_id.pow_const q)
    (fun u hu huM => by
      rw [abs_of_pos (Real.rpow_pos_of_pos hu q)]
      exact Real.rpow_le_rpow hu.le huM hq.le) hwm hwb

lemma intervalIntegrable_rpow (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) (hq : 0 < q) :
    IntervalIntegrable (fun x => Dfun g t x ^ q) volume (-R) R := by
  have h1 := h.intervalIntegrable_rpow_mul ht hq (w := fun _ => 1) (W := 1) measurable_const
    (by simp)
  simpa only [mul_one] using h1

lemma hasDerivAt_powInt (h : Setup R Λ a g) (ht : |t₀| * Λ < 1 / 4) (hq : 0 < q) :
    HasDerivAt (powInt g R q)
      (-(q * ∫ x in (-R)..R, Dfun g t₀ x ^ q * lowSlope a g t₀ x)) t₀ := by
  have h1 := h.hasDerivAt_integral_rpow ht hq (w := fun _ => 1) (W := 1) measurable_const
    (by simp)
  simp only [mul_one] at h1
  exact h1

lemma hasDerivAt_slopeInt (h : Setup R Λ a g) (ht : |t₀| * Λ < 1 / 4) (hq : 0 < q) :
    HasDerivAt (slopeInt a g R q)
      (-(q * ∫ x in (-R)..R, Dfun g t₀ x ^ q * lowSlope a g t₀ x * a x)) t₀ :=
  h.hasDerivAt_integral_rpow ht hq h.anti.measurable h.bdd

/-- The symmetry identity for the power integrals. -/
lemma integral_lowSlope_rpow (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) (hq : 0 < q) :
    (∫ x in (-R)..R, Dfun g t x ^ q * lowSlope a g t x) +
        t * ∫ x in (-R)..R, Dfun g t x ^ q * lowSlope a g t x * a x = slopeInt a g R q t := by
  have ht1 : |t| * Λ < 1 := by linarith
  have hρm := h.measurable_lowSlope ht1
  have hρb : ∀ x, |lowSlope a g t x| ≤ 2 * Λ := h.abs_lowSlope_le (by linarith)
  have i1 : IntervalIntegrable (fun x => Dfun g t x ^ q * lowSlope a g t x) volume (-R) R :=
    h.intervalIntegrable_rpow_mul ht hq hρm hρb
  have i2 : IntervalIntegrable (fun x => Dfun g t x ^ q * lowSlope a g t x * a x)
      volume (-R) R := by
    have h1 := h.intervalIntegrable_rpow_mul ht hq (hρm.mul h.anti.measurable) (W := 2 * Λ * Λ)
      (fun x => by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (hρb x) (h.bdd x) (abs_nonneg _) (by linarith [h.Λ_pos]))
    simpa only [Pi.mul_apply, mul_assoc] using h1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 (i2.const_mul t),
    slopeInt]
  have h2 := h.integral_symm ht (fun u => u ^ q)
  rw [show (∫ x in (-R)..R, Dfun g t x ^ q * a x) = ∫ x in (-R)..R, a x * Dfun g t x ^ q from
    intervalIntegral.integral_congr fun x _ => mul_comm _ _, ← h2]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [lowSlope]
  ring

/-- `d/dt (A + t B) = (1 - q) B`. -/
lemma hasDerivAt_powInt_add (h : Setup R Λ a g) (ht : |t₀| * Λ < 1 / 4) (hq : 0 < q) :
    HasDerivAt (fun t => powInt g R q t + t * slopeInt a g R q t)
      ((1 - q) * slopeInt a g R q t₀) t₀ := by
  have h1 := h.hasDerivAt_powInt ht hq
  have h2 := h.hasDerivAt_slopeInt ht hq
  have h3 : HasDerivAt (fun t => powInt g R q t + t * slopeInt a g R q t)
      (-(q * ∫ x in (-R)..R, Dfun g t₀ x ^ q * lowSlope a g t₀ x) +
        (1 * slopeInt a g R q t₀ +
          t₀ * -(q * ∫ x in (-R)..R, Dfun g t₀ x ^ q * lowSlope a g t₀ x * a x))) t₀ :=
    h1.add ((hasDerivAt_id t₀).mul h2)
  convert h3 using 1
  rw [← h.integral_lowSlope_rpow ht.le hq]
  ring

lemma powInt_add_eq (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) (hq : 0 < q) :
    powInt g R q t + t * slopeInt a g R q t =
      ∫ x in (-R)..R, (1 + t * a x) * Dfun g t x ^ q := by
  rw [powInt, slopeInt, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (h.intervalIntegrable_rpow ht hq)
      ((h.intervalIntegrable_rpow_mul ht hq h.anti.measurable h.bdd).const_mul t)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

lemma powInt_add_pos (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) (hq : 0 < q) :
    0 < powInt g R q t + t * slopeInt a g R q t := by
  have ht1 : |t| * Λ < 1 := by linarith
  have i1 : IntervalIntegrable (fun x => (1 + t * a x) * Dfun g t x ^ q) volume (-R) R := by
    have h1 := (h.intervalIntegrable_rpow ht hq).add
      ((h.intervalIntegrable_rpow_mul ht hq h.anti.measurable h.bdd).const_mul t)
    refine h1.congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  rw [h.powInt_add_eq ht hq]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on i1 (fun x hx => ?_)
    (by linarith [h.R_pos])
  exact mul_pos (h.one_add_pos ht1 x)
    (Real.rpow_pos_of_pos ((h.Dfun_pos_iff ht).2 (abs_lt.2 hx)) q)

/-- The power integral of the density of `Z + t Y`. -/
lemma integral_rpow_lineDensity (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) {K : Set (ℝ × ℝ)}
    (hK : K = chordSet R g) (hq : 0 < q) :
    ∫ z, lineDensity (uniformDensity K) t z ^ q =
      (volume K).toReal⁻¹ ^ q * (powInt g R q t + t * slopeInt a g R q t) := by
  rw [h.integral_lineDensity ht hK (Ψ := fun u => u ^ q) (Real.zero_rpow hq.ne'),
    h.powInt_add_eq ht hq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by linarith [h.R_pos])] at hx
  rw [Real.mul_rpow (inv_nonneg.2 ENNReal.toReal_nonneg) (h.Dfun_nonneg ht (abs_le.2 hx))]
  ring

lemma volume_pos (h : Setup R Λ a g) {K : Set (ℝ × ℝ)} (hK : K = chordSet R g) :
    0 < (volume K).toReal := by
  rw [h.volume_eq hK]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((h.continuous_g.add (h.continuous_g.comp continuous_neg)).intervalIntegrable _ _)
    (fun x hx => h.chord_pos (abs_lt.2 hx)) (by linarith [h.R_pos])

lemma halfChord_nonneg (h : Setup R Λ a g) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    0 ≤ halfChord g x := by
  have := h.chord_nonneg (abs_le.2 hx)
  simp only [halfChord]
  linarith

lemma Dfun_zero_rpow (h : Setup R Λ a g) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    Dfun g 0 x ^ q = 2 ^ q * halfChord g x ^ q := by
  rw [← Real.mul_rpow (by norm_num) (h.halfChord_nonneg hx), h.Dfun_zero, halfChord]
  congr 1
  ring

lemma powInt_zero (h : Setup R Λ a g) :
    powInt g R q 0 = 2 ^ q * ∫ z in (-R)..R, halfChord g z ^ q := by
  rw [powInt, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by linarith [h.R_pos])] at hx
  exact h.Dfun_zero_rpow hx

lemma slopeInt_zero (h : Setup R Λ a g) :
    slopeInt a g R q 0 = 2 ^ q * ∫ z in (-R)..R, halfChord g z ^ q * a z := by
  rw [slopeInt, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by linarith [h.R_pos])] at hx
  rw [h.Dfun_zero_rpow hx]
  ring

lemma slopeDeriv_zero (h : Setup R Λ a g) :
    ∫ x in (-R)..R, Dfun g 0 x ^ q * lowSlope a g 0 x * a x =
      2 ^ q * ∫ z in (-R)..R, halfChord g z ^ q * (a z * a (-z)) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by linarith [h.R_pos])] at hx
  rw [h.Dfun_zero_rpow hx, h.lowSlope_zero]
  ring

lemma integral_halfChord_rpow_pos (h : Setup R Λ a g) (hq : 0 < q) :
    0 < ∫ z in (-R)..R, halfChord g z ^ q := by
  have h1 := h.powInt_add_pos (t := 0) (by simp) hq
  rw [zero_mul, add_zero, h.powInt_zero] at h1
  exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos (by norm_num) q)).1 h1

/-- **The covariance identity (8.3)** for `q ≠ 1`, for global chord data. -/
theorem second_variation_of_ne_one (h : Setup R Λ a g) {K : Set (ℝ × ℝ)} (hK : K = chordSet R g)
    (hq : 0 < q) (hq1 : q ≠ 1) :
    ∃ N' : ℝ → ℝ,
      (∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (fun t => entropyPow q (lineDensity (uniformDensity K) t)) (N' t) t) ∧
      HasDerivAt N' (q * entropyPow q (lineDensity (uniformDensity K) 0) *
        (((∫ z in (-R)..R, halfChord g z ^ q * a z) / ∫ z in (-R)..R, halfChord g z ^ q) ^ 2 -
          (∫ z in (-R)..R, halfChord g z ^ q * (a z * a (-z))) /
            ∫ z in (-R)..R, halfChord g z ^ q)) 0 := by
  have hc : 0 < (volume K).toReal⁻¹ := inv_pos.2 (h.volume_pos hK)
  set c := (volume K).toReal⁻¹ with hc_def
  set S : ℝ → ℝ := fun t => powInt g R q t + t * slopeInt a g R q t with hS
  set Nf : ℝ → ℝ := fun t => (c ^ q * S t) ^ (1 - q)⁻¹ with hNf
  have h0 : |(0 : ℝ)| * Λ < 1 / 4 := by simp
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * Λ < 1 / 4 := h.eventually_small h0
  have hN_eq : ∀ t, |t| * Λ < 1 / 4 →
      entropyPow q (lineDensity (uniformDensity K) t) = Nf t := by
    intro t ht
    rw [entropyPow, ite_eq_right hq1, h.integral_rpow_lineDensity ht.le hK hq]
  have hSpos : ∀ t, |t| * Λ < 1 / 4 → 0 < S t := fun t ht => h.powInt_add_pos ht.le hq
  have hcq : 0 < c ^ q := Real.rpow_pos_of_pos hc q
  have hq1' : 1 - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq1)
  have hNf_deriv : ∀ t, |t| * Λ < 1 / 4 →
      HasDerivAt Nf (Nf t * slopeInt a g R q t / S t) t := by
    intro t ht
    have h1 := h.hasDerivAt_powInt_add ht hq
    have h2 : HasDerivAt Nf (c ^ q * ((1 - q) * slopeInt a g R q t) * (1 - q)⁻¹ *
        (c ^ q * S t) ^ ((1 - q)⁻¹ - 1)) t :=
      (h1.const_mul (c ^ q)).rpow_const (Or.inl (mul_pos hcq (hSpos t ht)).ne')
    convert h2 using 1
    have h3 := (hSpos t ht).ne'
    have h4 : Nf t = (c ^ q * S t) ^ (1 - q)⁻¹ := rfl
    rw [Real.rpow_sub_one (mul_pos hcq (hSpos t ht)).ne', h4]
    field_simp
  refine ⟨fun t => Nf t * slopeInt a g R q t / S t, ?_, ?_⟩
  · filter_upwards [eventually_eventually_nhds.2 hsmall] with t ht
    refine (hNf_deriv t ht.self_of_nhds).congr_of_eventuallyEq ?_
    filter_upwards [ht] with s hs using hN_eq s hs
  · have h1 := hNf_deriv 0 h0
    have h2 := h.hasDerivAt_slopeInt h0 hq
    have h3 := h.hasDerivAt_powInt_add h0 hq
    have h4 : HasDerivAt (fun t => Nf t * slopeInt a g R q t / S t)
        (((Nf 0 * slopeInt a g R q 0 / S 0 * slopeInt a g R q 0 +
          Nf 0 * -(q * ∫ x in (-R)..R, Dfun g 0 x ^ q * lowSlope a g 0 x * a x)) * S 0 -
          Nf 0 * slopeInt a g R q 0 * ((1 - q) * slopeInt a g R q 0)) / S 0 ^ 2) 0 :=
      (h1.mul h2).div h3 (hSpos 0 h0).ne'
    convert h4 using 1
    have hW := h.integral_halfChord_rpow_pos hq
    have hS0 : S 0 = 2 ^ q * ∫ z in (-R)..R, halfChord g z ^ q := by
      simp only [hS, zero_mul, add_zero, h.powInt_zero]
    have h2q : (0 : ℝ) < 2 ^ q := Real.rpow_pos_of_pos (by norm_num) q
    rw [hN_eq 0 h0, hS0, h.slopeInt_zero, h.slopeDeriv_zero]
    field_simp
    ring

lemma intervalIntegrable_negMulLog_mul (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) {c : ℝ}
    (hc : 0 < c) {w : ℝ → ℝ} {W : ℝ} (hwm : Measurable w) (hwb : ∀ x, |w x| ≤ W) :
    IntervalIntegrable (fun x => negMulLog (c * Dfun g t x) * w x) volume (-R) R :=
  h.intervalIntegrable_comp_Dfun ht (Ψ := fun u => negMulLog (c * u))
    (Real.continuous_negMulLog.measurable.comp (measurable_id.const_mul c))
    (fun u hu huM => by
      have h1 := mul_abs_log_le (mul_pos hc hu) (mul_le_mul_of_nonneg_left huM hc.le)
      rwa [negMulLog, abs_mul, abs_neg, abs_of_pos (mul_pos hc hu)]) hwm hwb

lemma intervalIntegrable_mulLog_mul (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) {c : ℝ}
    (hc : 0 < c) {w : ℝ → ℝ} {W : ℝ} (hwm : Measurable w) (hwb : ∀ x, |w x| ≤ W) :
    IntervalIntegrable (fun x => c * Dfun g t x * (log (c * Dfun g t x) + 1) * w x)
      volume (-R) R :=
  h.intervalIntegrable_comp_Dfun ht (Ψ := fun u => c * u * (log (c * u) + 1))
    (B := 1 + (c * (4 * (g 0 + Λ * R))) ^ 2 + c * (4 * (g 0 + Λ * R)))
    ((measurable_id.const_mul c).mul
      ((Real.measurable_log.comp (measurable_id.const_mul c)).add measurable_const))
    (fun u hu huM => by
      have h1 := mul_abs_log_le (mul_pos hc hu) (mul_le_mul_of_nonneg_left huM hc.le)
      have h2 : c * u ≤ c * (4 * (g 0 + Λ * R)) := mul_le_mul_of_nonneg_left huM hc.le
      have h3 : c * u * (log (c * u) + 1) = c * u * log (c * u) + c * u := by ring
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (mul_pos hc hu)]
      linarith) hwm hwb

/-- The symmetry identity for the entropy integrals. -/
lemma integral_lowSlope_entropy (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) {c : ℝ} (hc : 0 < c) :
    (∫ x in (-R)..R, c * Dfun g t x * (log (c * Dfun g t x) + 1) * lowSlope a g t x * 1) +
        t * ∫ x in (-R)..R,
          c * Dfun g t x * (log (c * Dfun g t x) + 1) * lowSlope a g t x * a x =
      ∫ x in (-R)..R, a x * (c * Dfun g t x * (log (c * Dfun g t x) + 1)) := by
  have ht1 : |t| * Λ < 1 := by linarith
  have hρm := h.measurable_lowSlope ht1
  have hρb : ∀ x, |lowSlope a g t x| ≤ 2 * Λ := h.abs_lowSlope_le (by linarith)
  have i1 : IntervalIntegrable
      (fun x => c * Dfun g t x * (log (c * Dfun g t x) + 1) * lowSlope a g t x * 1)
      volume (-R) R := by
    have h1 := h.intervalIntegrable_mulLog_mul ht hc hρm hρb
    simpa only [mul_one] using h1
  have i2 : IntervalIntegrable
      (fun x => c * Dfun g t x * (log (c * Dfun g t x) + 1) * lowSlope a g t x * a x)
      volume (-R) R := by
    have h1 := h.intervalIntegrable_mulLog_mul ht hc (hρm.mul h.anti.measurable)
      (W := 2 * Λ * Λ) (fun x => by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (hρb x) (h.bdd x) (abs_nonneg _) (by linarith [h.Λ_pos]))
    simpa only [Pi.mul_apply, mul_assoc] using h1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 (i2.const_mul t),
    ← h.integral_symm ht (fun u => c * u * (log (c * u) + 1))]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [lowSlope]
  ring

/-- The derivative of the entropy integral along the shear. -/
lemma hasDerivAt_entropy (h : Setup R Λ a g) (ht : |t₀| * Λ < 1 / 4) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun t => (∫ x in (-R)..R, negMulLog (c * Dfun g t x) * 1) +
        t * ∫ x in (-R)..R, negMulLog (c * Dfun g t x) * a x)
      (c * slopeInt a g R 1 t₀) t₀ := by
  have h1 := h.hasDerivAt_integral_negMulLog ht hc (w := fun _ => 1) (W := 1) measurable_const
    (by simp)
  have h2 := h.hasDerivAt_integral_negMulLog ht hc h.anti.measurable h.bdd
  have h3 : HasDerivAt (fun t => (∫ x in (-R)..R, negMulLog (c * Dfun g t x) * 1) +
        t * ∫ x in (-R)..R, negMulLog (c * Dfun g t x) * a x)
      ((∫ x in (-R)..R, c * Dfun g t₀ x * (log (c * Dfun g t₀ x) + 1) * lowSlope a g t₀ x * 1) +
        (1 * (∫ x in (-R)..R, negMulLog (c * Dfun g t₀ x) * a x) +
          t₀ * ∫ x in (-R)..R,
            c * Dfun g t₀ x * (log (c * Dfun g t₀ x) + 1) * lowSlope a g t₀ x * a x)) t₀ :=
    h1.add ((hasDerivAt_id t₀).mul h2)
  convert h3 using 1
  have h4 := h.integral_lowSlope_entropy ht.le hc
  have i1 : IntervalIntegrable (fun x => a x * (c * Dfun g t₀ x * (log (c * Dfun g t₀ x) + 1)))
      volume (-R) R := by
    have h5 := h.intervalIntegrable_mulLog_mul ht.le hc h.anti.measurable h.bdd
    simpa only [mul_comm] using h5
  have i2 := h.intervalIntegrable_negMulLog_mul ht.le hc h.anti.measurable h.bdd
  have h5 : c * slopeInt a g R 1 t₀ =
      (∫ x in (-R)..R, a x * (c * Dfun g t₀ x * (log (c * Dfun g t₀ x) + 1))) +
        ∫ x in (-R)..R, negMulLog (c * Dfun g t₀ x) * a x := by
    rw [← intervalIntegral.integral_add i1 i2, slopeInt, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Real.rpow_one, negMulLog]
    ring
  rw [h5, ← h4]
  ring

/-- The entropy integral of the density of `Z + t Y`. -/
lemma integral_negMulLog_lineDensity (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4)
    {K : Set (ℝ × ℝ)} (hK : K = chordSet R g) :
    ∫ z, negMulLog (lineDensity (uniformDensity K) t z) =
      (∫ x in (-R)..R, negMulLog ((volume K).toReal⁻¹ * Dfun g t x) * 1) +
        t * ∫ x in (-R)..R, negMulLog ((volume K).toReal⁻¹ * Dfun g t x) * a x := by
  have hc : 0 < (volume K).toReal⁻¹ := inv_pos.2 (h.volume_pos hK)
  have i1 := h.intervalIntegrable_negMulLog_mul ht hc (w := fun _ => 1) (W := 1)
    measurable_const (by simp)
  have i2 := h.intervalIntegrable_negMulLog_mul ht hc h.anti.measurable h.bdd
  rw [h.integral_lineDensity ht hK Real.negMulLog_zero, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add i1 (i2.const_mul t)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- **The covariance identity (8.3)** for `q = 1`, for global chord data. -/
theorem second_variation_one (h : Setup R Λ a g) {K : Set (ℝ × ℝ)} (hK : K = chordSet R g) :
    ∃ N' : ℝ → ℝ,
      (∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (fun t => entropyPow 1 (lineDensity (uniformDensity K) t)) (N' t) t) ∧
      HasDerivAt N' (1 * entropyPow 1 (lineDensity (uniformDensity K) 0) *
        (((∫ z in (-R)..R, halfChord g z ^ (1 : ℝ) * a z) /
            ∫ z in (-R)..R, halfChord g z ^ (1 : ℝ)) ^ 2 -
          (∫ z in (-R)..R, halfChord g z ^ (1 : ℝ) * (a z * a (-z))) /
            ∫ z in (-R)..R, halfChord g z ^ (1 : ℝ))) 0 := by
  have hc : 0 < (volume K).toReal⁻¹ := inv_pos.2 (h.volume_pos hK)
  have hvol : (volume K).toReal = 2 ^ (1 : ℝ) * ∫ z in (-R)..R, halfChord g z ^ (1 : ℝ) := by
    rw [h.volume_eq hK, ← h.powInt_zero, powInt]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Real.rpow_one, h.Dfun_zero]
  set c := (volume K).toReal⁻¹ with hc_def
  set E : ℝ → ℝ := fun t => (∫ x in (-R)..R, negMulLog (c * Dfun g t x) * 1) +
    t * ∫ x in (-R)..R, negMulLog (c * Dfun g t x) * a x with hE
  have h0 : |(0 : ℝ)| * Λ < 1 / 4 := by simp
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * Λ < 1 / 4 := h.eventually_small h0
  have hN_eq : ∀ t, |t| * Λ < 1 / 4 →
      entropyPow 1 (lineDensity (uniformDensity K) t) = exp (E t) := by
    intro t ht
    rw [entropyPow, ite_eq_left rfl, h.integral_negMulLog_lineDensity ht.le hK]
  have hE_deriv : ∀ t, |t| * Λ < 1 / 4 → HasDerivAt E (c * slopeInt a g R 1 t) t :=
    fun t ht => h.hasDerivAt_entropy ht hc
  refine ⟨fun t => exp (E t) * (c * slopeInt a g R 1 t), ?_, ?_⟩
  · filter_upwards [eventually_eventually_nhds.2 hsmall] with t ht
    refine (hE_deriv t ht.self_of_nhds).exp.congr_of_eventuallyEq ?_
    filter_upwards [ht] with s hs using hN_eq s hs
  · have h1 := (hE_deriv 0 h0).exp
    have h2 := (h.hasDerivAt_slopeInt h0 one_pos).const_mul c
    have h4 : HasDerivAt (fun t => exp (E t) * (c * slopeInt a g R 1 t))
        (exp (E 0) * (c * slopeInt a g R 1 0) * (c * slopeInt a g R 1 0) +
          exp (E 0) * (c * -(1 * ∫ x in (-R)..R, Dfun g 0 x ^ (1 : ℝ) * lowSlope a g 0 x * a x)))
        0 := h1.mul h2
    convert h4 using 1
    have hW := h.integral_halfChord_rpow_pos (q := 1) one_pos
    have hcW : c = (2 ^ (1 : ℝ) * ∫ z in (-R)..R, halfChord g z ^ (1 : ℝ))⁻¹ := by
      rw [hc_def, hvol]
    rw [hN_eq 0 h0, h.slopeInt_zero, h.slopeDeriv_zero, hcW]
    simp only [Real.rpow_one]
    simp only [Real.rpow_one] at hW
    field_simp
    ring

/-- **The covariance identity (8.3)** for global chord data. -/
theorem second_variation (h : Setup R Λ a g) {K : Set (ℝ × ℝ)} (hK : K = chordSet R g)
    (hq : 0 < q) :
    ∃ N' : ℝ → ℝ,
      (∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (fun t => entropyPow q (lineDensity (uniformDensity K) t)) (N' t) t) ∧
      HasDerivAt N' (q * entropyPow q (lineDensity (uniformDensity K) 0) *
        (((∫ z in (-R)..R, halfChord g z ^ q * a z) / ∫ z in (-R)..R, halfChord g z ^ q) ^ 2 -
          (∫ z in (-R)..R, halfChord g z ^ q * (a z * a (-z))) /
            ∫ z in (-R)..R, halfChord g z ^ q)) 0 := by
  rcases eq_or_ne q 1 with rfl | hq1
  · exact h.second_variation_one hK
  · exact h.second_variation_of_ne_one hK hq hq1

end Setup

end ChordVar

end BNT
