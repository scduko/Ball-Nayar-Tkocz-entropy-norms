/-
# Lemma 3.1 in the paper's form: the equality case

By the remainder identity (3.5), equality in (3.2) forces the remainder
`∫₀^∞ (T_q/L') L_q² (ψ')²` to vanish. Its integrand is continuous and nonnegative away from
`r_q`, with a positive factor in front of `(ψ')²`, so `ψ` is constant on each side of `r_q`; the
two constants agree because `ψ` has a limit at `r_q`. Hence `k - k_* = β L_q`, that is,
`m(r) = r (α + β L(r))`. Conversely, for such `m` the function `ψ` is constant, and
`E_ν k = k_*` since `ν` has mass one and `E_ν L = 1/q`.
-/
import BNT.WeightedVariance.Equality.Remainder

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace BNT

namespace Lemma31

namespace Hyp

variable {p m : ℝ → ℝ} {q : ℝ} (h : Hyp p m)
include h

lemma remainder_nonneg (hq : 0 < q) {rq : ℝ} : 0 ≤ remainder q p m rq :=
  setIntegral_nonneg measurableSet_Ioi fun _ hr => h.remInt_nonneg hq hr

/-! ### Vanishing remainder -/

section Vanishing

variable {rq : ℝ} (hrq : 0 < rq) (hL : avgDrop (logSlope p) rq = 1 / q)
include hrq hL

lemma deriv_psi_contOn : ContinuousOn (deriv (psi q p m rq)) (Ioi 0 ∩ {rq}ᶜ) := by
  have hℓc : ContinuousOn (fun r => avgDrop (logSlope p) r - 1 / q) (Ioi 0 ∩ {rq}ᶜ) :=
    (h.L_contOn.mono (inter_subset_left.trans Ioi_subset_Ici_self)).sub continuousOn_const
  have hE : ContinuousOn (fun r => (dev m r / r * (avgDrop (logSlope p) r - 1 / q) -
      (secant m r - secant m rq) * dropDeriv p r) / (avgDrop (logSlope p) r - 1 / q) ^ 2)
      (Ioi 0 ∩ {rq}ᶜ) :=
    ((((h.dev_contOn.mono inter_subset_left).div continuousOn_id
      fun r hr => ne_of_gt hr.1).mul hℓc).sub
        (((h.secant_contOn.mono inter_subset_left).sub continuousOn_const).mul
          (h.dropDeriv_contOn.mono inter_subset_left))).div (hℓc.pow 2)
      fun r hr => pow_ne_zero 2 (h.Lq_ne hrq hL hr.1 hr.2)
  exact hE.congr fun r hr => (h.psi_hasDerivAt hrq hL hr.1 hr.2).deriv

lemma remInt_contOn : ContinuousOn (remInt q p m rq) (Ioi 0 ∩ {rq}ᶜ) := by
  have hLc : ContinuousOn (avgDrop (logSlope p)) (Ioi 0 ∩ {rq}ᶜ) :=
    h.L_contOn.mono (inter_subset_left.trans Ioi_subset_Ici_self)
  exact (((((continuousOn_const.mul continuousOn_id).mul h.w_cont.continuousOn).mul hLc).div
    (h.dropDeriv_contOn.mono inter_subset_left) fun r hr => (h.dropDeriv_pos hr.1).ne').mul
      ((hLc.sub continuousOn_const).pow 2)).mul ((h.deriv_psi_contOn hrq hL).pow 2)

variable (hq : 0 < q) (h0 : remainder q p m rq = 0)
include hq h0

lemma deriv_psi_eq_zero {r : ℝ} (hr : 0 < r) (hne : r ≠ rq) : deriv (psi q p m rq) r = 0 := by
  obtain ⟨hI, -⟩ := h.remainder_eq hrq hL hq (m := m)
  rw [remainder_def, setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => h.remInt_nonneg hq hr) hI] at h0
  have hU : IsOpen (Ioi (0 : ℝ) ∩ {rq}ᶜ) := isOpen_Ioi.inter isOpen_compl_singleton
  have h1 : remInt q p m rq =ᵐ[volume.restrict (Ioi 0 ∩ {rq}ᶜ)] 0 :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left h0
  have h2 := Measure.eqOn_open_of_ae_eq h1 hU (h.remInt_contOn hrq hL) continuousOn_const
  have h3 : remInt q p m rq r = 0 := h2 ⟨hr, hne⟩
  unfold remInt at h3
  have hpos : 0 < 2 * r * weight q p r * avgDrop (logSlope p) r / dropDeriv p r *
      (avgDrop (logSlope p) r - 1 / q) ^ 2 := by
    have h4 := h.Lq_ne hrq hL hr hne
    have h5 := h.w_pos hq r
    have h6 := h.L_pos hr
    have h7 := h.dropDeriv_pos hr
    positivity
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 hpos.ne'
  · exact (pow_eq_zero_iff two_ne_zero).1 h4

/-- If the remainder vanishes, `ψ` is constant away from `r_q`. -/
lemma psi_eq_of_remainder_eq_zero {r : ℝ} (hr : 0 < r) (hne : r ≠ rq) :
    psi q p m rq r = dev m rq / rq / dropDeriv p rq := by
  have hd : ∀ s, 0 < s → s ≠ rq → deriv (psi q p m rq) s = 0 :=
    fun s hs hsne => h.deriv_psi_eq_zero hrq hL hq h0 hs hsne
  have hdiff : ∀ s, 0 < s → s ≠ rq → DifferentiableAt ℝ (psi q p m rq) s :=
    fun s hs hsne => (h.psi_hasDerivAt hrq hL hs hsne).differentiableAt
  have hlim := h.tendsto_psi (m := m) hrq hL
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hconst : ∀ s ∈ Ioo 0 rq, psi q p m rq s = psi q p m rq r := fun s hs =>
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun x hx => (hdiff x hx.1 hx.2.ne).differentiableWithinAt)
        (fun x hx => hd x hx.1 hx.2.ne) hs ⟨hr, hlt⟩
    have h1 : Tendsto (psi q p m rq) (𝓝[<] rq) (𝓝 (psi q p m rq r)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hrq] with s hs
      exact (hconst s hs).symm
    have h2 : Tendsto (psi q p m rq) (𝓝[<] rq) (𝓝 (dev m rq / rq / dropDeriv p rq)) :=
      hlim.mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
    exact tendsto_nhds_unique h1 h2
  · have hconst : ∀ s ∈ Ioi rq, psi q p m rq s = psi q p m rq r := fun s hs =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun x hx => (hdiff x (hrq.trans hx) (ne_of_gt hx)).differentiableWithinAt)
        (fun x hx => hd x (hrq.trans hx) (ne_of_gt hx)) hs hgt
    have h1 : Tendsto (psi q p m rq) (𝓝[>] rq) (𝓝 (psi q p m rq r)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hconst s hs).symm
    have h2 : Tendsto (psi q p m rq) (𝓝[>] rq) (𝓝 (dev m rq / rq / dropDeriv p rq)) :=
      hlim.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
    exact tendsto_nhds_unique h1 h2

/-- If the remainder vanishes, `k - k_*` is a multiple of `L_q`. -/
lemma secant_eq_of_remainder_eq_zero {r : ℝ} (hr : 0 < r) :
    secant m r = secant m rq +
      dev m rq / rq / dropDeriv p rq * (avgDrop (logSlope p) r - 1 / q) := by
  rcases eq_or_ne r rq with heq | hne
  · rw [heq, hL]
    ring
  · have := h.psi_eq_of_remainder_eq_zero hrq hL hq h0 hr hne
    unfold psi at this
    rw [div_eq_iff (h.Lq_ne hrq hL hr hne)] at this
    linarith

end Vanishing

/-! ### The extremal functions `m(r) = r (α + β L(r))` -/

section Affine

variable {α β : ℝ} (hm : ∀ r, 0 < r → m r = r * (α + β * avgDrop (logSlope p) r))
include hm

omit h in
lemma secant_of_affine {r : ℝ} (hr : 0 < r) : secant m r = α + β * avgDrop (logSlope p) r := by
  unfold secant
  rw [hm r hr]
  field_simp

lemma psi_of_affine {rq : ℝ} (hrq : 0 < rq) (hL : avgDrop (logSlope p) rq = 1 / q) {r : ℝ}
    (hr : 0 < r) (hne : r ≠ rq) : psi q p m rq r = β := by
  unfold psi
  rw [secant_of_affine hm hr, secant_of_affine hm hrq, hL, div_eq_iff (h.Lq_ne hrq hL hr hne)]
  ring

lemma remainder_of_affine {rq : ℝ} (hrq : 0 < rq) (hL : avgDrop (logSlope p) rq = 1 / q) :
    remainder q p m rq = 0 := by
  rw [remainder_def]
  have h0 : ∀ r ∈ Ioi (0 : ℝ), remInt q p m rq r = 0 := by
    intro r hr
    rcases eq_or_ne r rq with heq | hne
    · simp [remInt, heq, hL]
    · have hev : psi q p m rq =ᶠ[𝓝 r] fun _ => β := by
        filter_upwards [(isOpen_Ioi.inter isOpen_compl_singleton).mem_nhds
          (show r ∈ Ioi (0 : ℝ) ∩ {rq}ᶜ from ⟨hr, hne⟩)] with s hs
        exact h.psi_of_affine hm hrq hL hs.1 hs.2
      have hd : deriv (psi q p m rq) r = 0 := by
        rw [hev.deriv_eq]
        simp
      simp [remInt, hd]
  rw [setIntegral_congr_fun measurableSet_Ioi h0]
  simp

lemma mixMean_of_affine (hq : 0 < q) : mixMean q p m = α + β / q := by
  rw [h.mixMean_eq hq]
  have hd : ∀ r ∈ Ioi (0 : ℝ), weight q p r * deriv m r =
      α * weight q p r + β / q * (weight q p r * (q * r * logSlope p r)) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hev : m =ᶠ[𝓝 r] fun r => r * (α + β * avgDrop (logSlope p) r) := by
      filter_upwards [Ioi_mem_nhds hr0] with s hs using hm s hs
    have hder : HasDerivAt (fun r => r * (α + β * avgDrop (logSlope p) r))
        (1 * (α + β * avgDrop (logSlope p) r) + r * (β * dropDeriv p r)) r :=
      (hasDerivAt_id' r).mul (((h.L_hasDerivAt hr0).const_mul β).const_add α)
    have hq0 := hq.ne'
    have hr0' := hr0.ne'
    rw [hev.deriv_eq, hder.deriv]
    unfold dropDeriv
    field_simp
    ring
  have hI1 : IntegrableOn (fun r => α * weight q p r) (Ioi 0) := (h.integrableOn_w hq).const_mul α
  have hI2 : IntegrableOn (fun r => β / q * (weight q p r * (q * r * logSlope p r))) (Ioi 0) :=
    (h.integrableOn_w_mul hq (((PG.const q).mul PG.id).mul h.pg_a)
      ((measurable_const.mul measurable_id).mul h.a_cont.measurable)).const_mul (β / q)
  rw [setIntegral_congr_fun measurableSet_Ioi hd, integral_add hI1 hI2, integral_const_mul,
    integral_const_mul, h.integral_w_ra hq]
  have := h.two_integral_w hq
  linear_combination (α + β / q) * this

end Affine

end Hyp

end Lemma31

end BNT
