/-
# Lemma 3.1 in the paper's form: the weighted Poincaré identity

Let `r_q` be the zero of `L_q = L - 1/q`, `k_* = k(r_q)`, `ψ = (k - k_*)/L_q` and
`T_q = 2 r w L`. The paper obtains

`∫₀^∞ (T_q/L') (k')² dr = ∫₀^∞ (k - k_*)² dν + ∫₀^∞ (T_q/L') L_q² (ψ')² dr`

by multiplying `(k')² = L' (L_q ψ²)' + L_q² (ψ')²` by `T_q/L'` and integrating by parts with
`T_q' = 2 r w' L_q`. Here this is done on `(0, r_q)` and `(r_q, ∞)` separately: the function

`G = T_q (k - k_*)² / L_q = T_q (k - k_*) ψ`

is continuous on `[0, ∞)`, vanishes at `0`, at `r_q` and at infinity, and away from `r_q`

`G' = (T_q/L') (k')² - 2 q r a w (k - k_*)² - (T_q/L') L_q² (ψ')²`.

Since the last term is nonnegative, its integrability comes for free.
-/
import BNT.WeightedVariance.Equality.Parts

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace BNT

namespace Lemma31

/-! ### Integrating a derivative with a nonnegative part -/

/-- If `G' = F - R` on `(α, β)` with `F` integrable and continuous and `R ≥ 0`, then `R` is
integrable and `∫ R = ∫ F - (G β - G α)`. -/
lemma integral_nonneg_part_Ioc {F G R : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hF : IntegrableOn F (Ioc α β)) (hFc : ContinuousOn F (Ioo α β))
    (hG : ContinuousOn G (Icc α β)) (hd : ∀ r ∈ Ioo α β, HasDerivAt G (F r - R r) r)
    (hR : ∀ r ∈ Ioo α β, 0 ≤ R r) :
    IntegrableOn R (Ioc α β) ∧
      ∫ r in Ioc α β, R r = (∫ r in Ioc α β, F r) - (G β - G α) := by
  have hFi : IntervalIntegrable F volume α β :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ).2 hF
  set H : ℝ → ℝ := fun r => (∫ x in α..r, F x) - G r with hH
  have hHc : ContinuousOn H (Icc α β) := by
    have := intervalIntegral.continuousOn_primitive_interval' hFi left_mem_uIcc
    rw [uIcc_of_le hαβ] at this
    exact this.sub hG
  have hHd : ∀ r ∈ Ioo α β, HasDerivAt H (R r) r := by
    intro r hr
    have h1 : HasDerivAt (fun u => ∫ x in α..u, F x) (F r) r :=
      intervalIntegral.integral_hasDerivAt_right
        (hFi.mono_set (by
          rw [uIcc_of_le hαβ, uIcc_of_le hr.1.le]
          exact Icc_subset_Icc_right hr.2.le))
        (hFc.stronglyMeasurableAtFilter isOpen_Ioo r hr)
        (hFc.continuousAt (Ioo_mem_nhds hr.1 hr.2))
    exact (h1.sub (hd r hr)).congr_deriv (by ring)
  have hRi : IntegrableOn R (Ioc α β) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hHc hHd hR
  refine ⟨hRi, ?_⟩
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαβ hHc hHd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ).2 hRi)
  rw [intervalIntegral.integral_of_le hαβ] at this
  rw [this, hH]
  simp only [intervalIntegral.integral_same]
  rw [intervalIntegral.integral_of_le hαβ]
  ring

/-- If `G' = F - R` on `(α, ∞)` with `F` integrable and continuous, `R ≥ 0` and `G → 0` at
infinity, then `R` is integrable and `∫ R = ∫ F + G α`. -/
lemma integral_nonneg_part_Ioi {F G R : ℝ → ℝ} {α : ℝ}
    (hF : IntegrableOn F (Ioi α)) (hFc : ContinuousOn F (Ioi α))
    (hG : ContinuousWithinAt G (Ici α) α) (hd : ∀ r ∈ Ioi α, HasDerivAt G (F r - R r) r)
    (hR : ∀ r ∈ Ioi α, 0 ≤ R r) (hlim : Tendsto G atTop (𝓝 0)) :
    IntegrableOn R (Ioi α) ∧ ∫ r in Ioi α, R r = (∫ r in Ioi α, F r) + G α := by
  have hFi : ∀ b, α ≤ b → IntervalIntegrable F volume α b := fun b hb =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 (hF.mono_set Ioc_subset_Ioi_self)
  set H : ℝ → ℝ := fun r => (∫ x in α..r, F x) - G r with hH
  have hHc : ContinuousWithinAt H (Ici α) α := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (hFi (α + 1) (by linarith))
      left_mem_uIcc
    rw [uIcc_of_le (by linarith : α ≤ α + 1)] at h1
    have h2 : ContinuousWithinAt (fun b => ∫ x in α..b, F x) (Ici α) α :=
      (h1 α (left_mem_Icc.2 (by linarith))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE (by linarith))
    exact h2.sub hG
  have hHd : ∀ r ∈ Ioi α, HasDerivAt H (R r) r := by
    intro r hr
    have h1 : HasDerivAt (fun u => ∫ x in α..u, F x) (F r) r :=
      intervalIntegral.integral_hasDerivAt_right (hFi r (le_of_lt hr))
        (hFc.stronglyMeasurableAtFilter isOpen_Ioi r hr)
        (hFc.continuousAt (Ioi_mem_nhds hr))
    exact (h1.sub (hd r hr)).congr_deriv (by ring)
  have hHlim : Tendsto H atTop (𝓝 ((∫ r in Ioi α, F r) - 0)) :=
    (intervalIntegral_tendsto_integral_Ioi α hF tendsto_id).sub hlim
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hHc hHd hR hHlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hHc hHd hR hHlim, hH]
  simp only [intervalIntegral.integral_same]
  ring

/-! ### The functions entering the identity -/

/-- `T_q = 2 r w L`. -/
noncomputable def tail (q : ℝ) (p : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * r * weight q p r * avgDrop (logSlope p) r

/-- The integrand `(T_q/L') (k')²`, with `k' = d/r`. -/
noncomputable def energy (q : ℝ) (p m : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * r * weight q p r * avgDrop (logSlope p) r / dropDeriv p r * (dev m r / r) ^ 2

/-- The integrand `(T_q/L') L_q² (ψ')²` of the remainder. -/
noncomputable def remInt (q : ℝ) (p m : ℝ → ℝ) (rq r : ℝ) : ℝ :=
  2 * r * weight q p r * avgDrop (logSlope p) r / dropDeriv p r *
    (avgDrop (logSlope p) r - 1 / q) ^ 2 * deriv (psi q p m rq) r ^ 2

/-- The boundary function `G = T_q (k - k_*) ψ = T_q (k - k_*)² / L_q`. -/
noncomputable def bdry (q : ℝ) (p m : ℝ → ℝ) (rq r : ℝ) : ℝ :=
  tail q p r * ((secant m r - secant m rq) * psi q p m rq r)

/-- The integrable part `(T_q/L') (k')² - 2 q r a w (k - k_*)²` of `G'`. -/
noncomputable def source (q : ℝ) (p m : ℝ → ℝ) (rq r : ℝ) : ℝ :=
  energy q p m r -
    2 * (weight q p r * (q * r * logSlope p r) * (secant m r - secant m rq) ^ 2)

lemma remainder_def (q : ℝ) (p m : ℝ → ℝ) (rq : ℝ) :
    remainder q p m rq = ∫ r in Ioi 0, remInt q p m rq r := rfl

namespace Hyp

variable {p m : ℝ → ℝ} {q : ℝ} (h : Hyp p m)
include h

section Energy

lemma energy_eq {r : ℝ} (hr : 0 < r) :
    energy q p m r =
      weight q p r * (2 * (logSlope p r / dropDeriv p r - 1) * dev m r ^ 2) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hL' : dropDeriv p r ≠ 0 := (h.dropDeriv_pos hr).ne'
  have hLr : avgDrop (logSlope p) r = r * (logSlope p r - dropDeriv p r) := by
    unfold dropDeriv
    field_simp
    ring
  unfold energy
  rw [hLr]
  field_simp

lemma energy_contOn : ContinuousOn (energy q p m) (Ioi 0) := by
  have hL : ContinuousOn (avgDrop (logSlope p)) (Ioi 0) := h.L_contOn.mono Ioi_subset_Ici_self
  exact ((((continuousOn_const.mul continuousOn_id).mul h.w_cont.continuousOn).mul hL).div
    h.dropDeriv_contOn fun r hr => (h.dropDeriv_pos hr).ne').mul
      ((h.dev_contOn.div continuousOn_id fun r hr => ne_of_gt hr).pow 2)

variable (hq : 0 < q)
include hq

lemma integrableOn_energy : IntegrableOn (energy q p m) (Ioi 0) :=
  h.integrableOn_of_eq hq
    (((PG.const 2).mul (h.pg_ratio.sub (PG.const 1))).mul (h.pg_dev.pow 2))
    ((measurable_const.mul ((h.a_cont.measurable.div h.measurable_dropDeriv).sub
      measurable_const)).mul (h.measurable_dev.pow_const 2))
    fun _ hr => h.energy_eq hr

/-- The right side of (3.2) splits as `2 ∫₀^∞ w d² + ∫₀^∞ (T_q/L') (k')²`. -/
lemma bound_eq :
    bound q p m = 2 * (∫ r in Ioi 0, weight q p r * dev m r ^ 2) +
      ∫ r in Ioi 0, energy q p m r := by
  have h1 := h.integrableOn_w_dev_sq hq (m := m)
  have h2 := h.integrableOn_energy hq (m := m)
  have h3 : IntegrableOn (fun r => 1 / 2 * energy q p m r) (Ioi 0) := h2.const_mul _
  unfold bound
  have e : ∫ r in Ioi 0, weight q p r * (logSlope p r / dropDeriv p r) * dev m r ^ 2 =
      ∫ r in Ioi 0, (weight q p r * dev m r ^ 2 + 1 / 2 * energy q p m r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [h.energy_eq hr]
    ring
  rw [e, integral_add h1 h3, integral_const_mul]
  ring

end Energy

/-! ### The zero `r_q` of `L_q` -/

section Zero

variable {rq : ℝ} (hrq : 0 < rq) (hL : avgDrop (logSlope p) rq = 1 / q)
include hrq hL

lemma Lq_ne {r : ℝ} (hr : 0 < r) (hne : r ≠ rq) : avgDrop (logSlope p) r - 1 / q ≠ 0 := by
  rw [← hL]
  intro h0
  exact hne (h.L_strictMonoOn.injOn (mem_Ici.2 hr.le) (mem_Ici.2 hrq.le) (sub_eq_zero.1 h0))

lemma Lq_pos {r : ℝ} (hr : rq < r) : 0 < avgDrop (logSlope p) r - 1 / q := by
  rw [← hL]
  exact sub_pos.2 (h.L_strictMonoOn (mem_Ici.2 hrq.le) (mem_Ici.2 (hrq.trans hr).le) hr)

lemma psi_hasDerivAt {r : ℝ} (hr : 0 < r) (hne : r ≠ rq) :
    HasDerivAt (psi q p m rq)
      ((dev m r / r * (avgDrop (logSlope p) r - 1 / q) -
        (secant m r - secant m rq) * dropDeriv p r) / (avgDrop (logSlope p) r - 1 / q) ^ 2) r :=
  ((h.secant_hasDerivAt hr.ne').sub_const (secant m rq)).div
    ((h.L_hasDerivAt hr).sub_const (1 / q)) (h.Lq_ne hrq hL hr hne)

/-- `ψ` has a limit at `r_q`. -/
lemma tendsto_psi :
    Tendsto (psi q p m rq) (𝓝[≠] rq) (𝓝 (dev m rq / rq / dropDeriv p rq)) := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 (h.secant_hasDerivAt (m := m) hrq.ne')
  have h2 := hasDerivAt_iff_tendsto_slope.1 (h.L_hasDerivAt hrq)
  refine (h1.div h2 (h.dropDeriv_pos hrq).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : r - rq ≠ 0 := sub_ne_zero.2 hr
  simp only [Pi.div_apply, slope, vsub_eq_sub, smul_eq_mul, psi, hL]
  rw [mul_div_mul_left _ _ (inv_ne_zero hr')]

variable (hq : 0 < q)
include hq

omit hrq hL in
/-- The tail identity (3.4) in differentiated form: `T_q' = 2 r w' L_q = -2 q r a w L_q`. -/
lemma tail_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (tail q p)
      (-(2 * r * (q * logSlope p r * weight q p r) * (avgDrop (logSlope p) r - 1 / q))) r := by
  have := (((hasDerivAt_id' r).const_mul 2).mul (h.w_hasDerivAt (q := q) r)).mul
    (h.L_hasDerivAt hr)
  refine this.congr_deriv ?_
  have hr0 := hr.ne'
  have hq0 := hq.ne'
  simp only [dropDeriv, Pi.mul_apply]
  field_simp
  ring

/-- `G' = (T_q/L') (k')² - 2 q r a w (k - k_*)² - (T_q/L') L_q² (ψ')²` away from `r_q`. -/
lemma bdry_hasDerivAt {r : ℝ} (hr : 0 < r) (hne : r ≠ rq) :
    HasDerivAt (bdry q p m rq) (source q p m rq r - remInt q p m rq r) r := by
  have hψ := h.psi_hasDerivAt (m := m) hrq hL hr hne
  have hT := h.tail_hasDerivAt hq hr
  have hu := (h.secant_hasDerivAt (m := m) hr.ne').sub_const (secant m rq)
  have := hT.mul (hu.mul hψ)
  refine this.congr_deriv ?_
  have hℓ := h.Lq_ne hrq hL hr hne
  have hL' := (h.dropDeriv_pos hr).ne'
  have hr0 := hr.ne'
  simp only [source, energy, remInt, hψ.deriv, tail, psi, Pi.mul_apply]
  generalize avgDrop (logSlope p) r - 1 / q = ℓ at hℓ ⊢
  field_simp
  ring

omit h hrq hL hq in
lemma bdry_zero : bdry q p m rq 0 = 0 := by simp [bdry, tail]

omit h hrq hL hq in
lemma bdry_rq : bdry q p m rq rq = 0 := by simp [bdry]

omit hrq hL in
lemma bdry_tendsto_zero : Tendsto (bdry q p m rq) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hw : Tendsto (weight q p) (𝓝[>] 0) (𝓝 (weight q p 0)) :=
    (h.w_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hLt : Tendsto (avgDrop (logSlope p)) (𝓝[>] 0) (𝓝 0) := by
    have := (h.L_contOn 0 (mem_Ici.2 le_rfl)).mono Ioi_subset_Ici_self
    rw [ContinuousWithinAt, avgDrop_zero] at this
    exact this
  have hT : Tendsto (tail q p) (𝓝[>] 0) (𝓝 (2 * 0 * weight q p 0 * 0)) :=
    ((hid.const_mul 2).mul hw).mul hLt
  have hu : Tendsto (fun r => secant m r - secant m rq) (𝓝[>] 0)
      (𝓝 (deriv m 0 - secant m rq)) := h.tendsto_secant_zero.sub_const _
  have hψ : Tendsto (psi q p m rq) (𝓝[>] 0)
      (𝓝 ((deriv m 0 - secant m rq) / (0 - 1 / q))) :=
    hu.div (hLt.sub_const _) (by simp [hq.ne'])
  have := hT.mul (hu.mul hψ)
  have e : 2 * 0 * weight q p 0 * 0 * ((deriv m 0 - secant m rq) *
      ((deriv m 0 - secant m rq) / (0 - 1 / q))) = 0 := by ring
  rw [e] at this
  exact this

lemma bdry_continuousAt : ContinuousAt (bdry q p m rq) rq := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, bdry_rq]
  have hT : Tendsto (tail q p) (𝓝[≠] rq) (𝓝 (tail q p rq)) :=
    ((h.tail_hasDerivAt hq hrq).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun r => secant m r - secant m rq) (𝓝[≠] rq)
      (𝓝 (secant m rq - secant m rq)) :=
    (((h.secant_contAt hrq.ne').tendsto).mono_left nhdsWithin_le_nhds).sub_const _
  have := hT.mul (hu.mul (h.tendsto_psi hrq hL))
  have e : tail q p rq * ((secant m rq - secant m rq) * (dev m rq / rq / dropDeriv p rq)) = 0 := by
    ring
  rw [e] at this
  exact this

lemma bdry_tendsto_atTop : Tendsto (bdry q p m rq) atTop (𝓝 0) := by
  set δ := avgDrop (logSlope p) (rq + 1) - 1 / q with hδ
  have hδ0 : 0 < δ := h.Lq_pos hrq hL (by linarith)
  have hpg : PG (fun r => 2 * r * avgDrop (logSlope p) r *
      (secant m r - secant m rq) ^ 2 * δ⁻¹) :=
    ((((PG.const 2).mul PG.id).mul h.pg_L).mul
      ((h.pg_secant.sub (PG.const (secant m rq))).pow 2)).mul (PG.const δ⁻¹)
  refine squeeze_zero_norm' ?_ (h.tendsto_w_mul hq hpg)
  filter_upwards [eventually_ge_atTop (rq + 1)] with r hr
  have hr0 : 0 < r := by linarith
  have hℓ : δ ≤ avgDrop (logSlope p) r - 1 / q := by
    have := h.L_strictMonoOn.monotoneOn (mem_Ici.2 (by linarith : (0 : ℝ) ≤ rq + 1))
      (mem_Ici.2 hr0.le) hr
    rw [hδ]
    linarith
  have hℓ0 : 0 < avgDrop (logSlope p) r - 1 / q := hδ0.trans_le hℓ
  have hT : 0 ≤ 2 * r * weight q p r * avgDrop (logSlope p) r :=
    mul_nonneg (mul_nonneg (by positivity) (h.w_pos hq r).le) (h.L_nonneg hr0.le)
  have e : bdry q p m rq r = 2 * r * weight q p r * avgDrop (logSlope p) r *
      ((secant m r - secant m rq) ^ 2 / (avgDrop (logSlope p) r - 1 / q)) := by
    simp only [bdry, tail, psi]
    ring
  rw [e, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hT (div_nonneg (sq_nonneg _) hℓ0.le))]
  calc 2 * r * weight q p r * avgDrop (logSlope p) r *
        ((secant m r - secant m rq) ^ 2 / (avgDrop (logSlope p) r - 1 / q))
      ≤ 2 * r * weight q p r * avgDrop (logSlope p) r *
        ((secant m r - secant m rq) ^ 2 / δ) := by gcongr
    _ = weight q p r * (2 * r * avgDrop (logSlope p) r *
        (secant m r - secant m rq) ^ 2 * δ⁻¹) := by
        rw [div_eq_mul_inv]
        ring

omit hrq hL in
lemma remInt_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ remInt q p m rq r :=
  mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (h.w_pos hq r).le) (h.L_nonneg hr.le)) (h.dropDeriv_pos hr).le) (sq_nonneg _)) (sq_nonneg _)

omit hrq hL in
lemma integrableOn_source : IntegrableOn (source q p m rq) (Ioi 0) :=
  (h.integrableOn_energy hq).sub ((h.integrableOn_nu_sq hq (secant m rq)).const_mul 2)

omit hrq hL hq in
lemma source_contOn : ContinuousOn (source q p m rq) (Ioi 0) :=
  h.energy_contOn.sub (continuousOn_const.mul
    ((h.w_cont.continuousOn.mul ((continuousOn_const.mul continuousOn_id).mul
      h.a_cont.continuousOn)).mul ((h.secant_contOn.sub continuousOn_const).pow 2)))

/-- **The weighted Poincaré identity with remainder**: the remainder integrand is integrable and
`∫₀^∞ (T_q/L') L_q² (ψ')² = ∫₀^∞ (T_q/L') (k')² - ∫₀^∞ (k - k_*)² dν`. -/
lemma remainder_eq :
    IntegrableOn (remInt q p m rq) (Ioi 0) ∧
      remainder q p m rq = (∫ r in Ioi 0, energy q p m r) -
        2 * ∫ r in Ioi 0, weight q p r * (q * r * logSlope p r) *
          (secant m r - secant m rq) ^ 2 := by
  have hFint := h.integrableOn_source hq (m := m) (rq := rq)
  have hFc := h.source_contOn (q := q) (m := m) (rq := rq)
  have hGrq := h.bdry_continuousAt (m := m) hrq hL hq
  have hGc : ContinuousOn (bdry q p m rq) (Icc 0 rq) := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hr0
    · exact (continuousWithinAt_Ici_zero bdry_zero (h.bdry_tendsto_zero hq)).mono
        Icc_subset_Ici_self
    rcases hr.2.eq_or_lt with rfl | hr1
    · exact hGrq.continuousWithinAt
    · exact (h.bdry_hasDerivAt hrq hL hq hr0 hr1.ne).continuousAt.continuousWithinAt
  obtain ⟨hI1, e1⟩ := integral_nonneg_part_Ioc hrq.le (hFint.mono_set Ioc_subset_Ioi_self)
    (hFc.mono Ioo_subset_Ioi_self) hGc
    (fun r hr => h.bdry_hasDerivAt hrq hL hq hr.1 hr.2.ne)
    (fun r hr => h.remInt_nonneg hq hr.1)
  obtain ⟨hI2, e2⟩ := integral_nonneg_part_Ioi (hFint.mono_set (Ioi_subset_Ioi hrq.le))
    (hFc.mono (Ioi_subset_Ioi hrq.le)) hGrq.continuousWithinAt
    (fun r hr => h.bdry_hasDerivAt hrq hL hq (hrq.trans hr) (ne_of_gt hr))
    (fun r hr => h.remInt_nonneg hq (hrq.trans hr)) (h.bdry_tendsto_atTop hrq hL hq)
  have hI : IntegrableOn (remInt q p m rq) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hrq.le]
    exact hI1.union hI2
  refine ⟨hI, ?_⟩
  have e3 : ∫ r in Ioi 0, source q p m rq r = (∫ r in Ioi 0, energy q p m r) -
      2 * ∫ r in Ioi 0, weight q p r * (q * r * logSlope p r) *
        (secant m r - secant m rq) ^ 2 := by
    unfold source
    rw [integral_sub (h.integrableOn_energy hq)
      ((h.integrableOn_nu_sq hq (secant m rq)).const_mul 2), integral_const_mul]
  have e4 : ∫ r in Ioi 0, source q p m rq r =
      (∫ r in Ioc 0 rq, source q p m rq r) + ∫ r in Ioi rq, source q p m rq r := by
    rw [← Ioc_union_Ioi_eq_Ioi hrq.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hFint.mono_set Ioc_subset_Ioi_self) (hFint.mono_set (Ioi_subset_Ioi hrq.le))]
  have e5 : ∫ r in Ioi 0, remInt q p m rq r =
      (∫ r in Ioc 0 rq, remInt q p m rq r) + ∫ r in Ioi rq, remInt q p m rq r := by
    rw [← Ioc_union_Ioi_eq_Ioi hrq.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hI1 hI2]
  rw [remainder_def, e5, e1, e2, ← e3, e4, bdry_zero, bdry_rq]
  ring

end Zero

end Hyp

end Lemma31

end BNT
