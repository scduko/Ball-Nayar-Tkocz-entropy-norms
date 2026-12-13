/-
# Lemma 3.1: a variance bound for the conditional mean

We prove the core one-dimensional inequality behind Lemma 3.1 of the paper, in a form that
avoids integrability side conditions: all integrals are lower Lebesgue integrals of nonnegative
functions on `(0, ∞)`.

Setting: `w` is a weight on `(0, ∞)` with `w' = -q a w` and `w → 0` at infinity (in the
application `w = p^q` for the marginal density `p`, and `a = -p'/p`), `a ≥ 0` is nondecreasing,
`m` is a `C¹` function with `m 0 = 0` (the conditional mean), and
`L r = (1/r) ∫₀ʳ s a(s) ds` is the average logarithmic drop.
Writing `d r = m' r - m r / r`, the hypothesis `hB` is the output of Proposition 4.1:
`B r - 2 b d r + L'(r) b² ≥ 0` for all `b`, where `L' = a - L / r`.

Conclusion: for a suitable constant `c`, `∫₀^∞ w (m' - c)² ≤ ∫₀^∞ w a B`.

Compared with the paper we replace the integration-by-parts argument for
`Var_ν(k) ≤ ∫ T_q (k')² / L'` by the Cauchy–Schwarz inequality on `[r_q, r]` and Tonelli's
theorem (the classical proof of the Chernoff–Cacoullos–Klaassen inequality); this needs no
boundary terms.
-/
import BNT.Defs
import BNT.WeightedVariance.Lintegral

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- The average logarithmic drop `L(r) = (1/r) ∫₀ʳ s a(s) ds` (equation (1.6) of the paper,
with `a = φ'`). -/
noncomputable def avgDrop (a : ℝ → ℝ) (r : ℝ) : ℝ := (∫ s in (0 : ℝ)..r, s * a s) / r

section Helpers

variable {a : ℝ → ℝ}

lemma avgDrop_zero (a : ℝ → ℝ) : avgDrop a 0 = 0 := by simp [avgDrop]

lemma integral_mul_self_bounds (ha_cont : ContinuousOn a (Ici 0))
    (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r) (ha_mono : MonotoneOn a (Ici 0)) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ∫ s in (0 : ℝ)..r, s * a s ∧ ∫ s in (0 : ℝ)..r, s * a s ≤ a r * r ^ 2 / 2 := by
  have hint : IntervalIntegrable (fun s => s * a s) volume 0 r :=
    ((continuousOn_id.mul ha_cont).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr
  refine ⟨intervalIntegral.integral_nonneg hr fun u hu => mul_nonneg hu.1 (ha_nonneg u hu.1), ?_⟩
  calc ∫ s in (0 : ℝ)..r, s * a s ≤ ∫ s in (0 : ℝ)..r, s * a r :=
        intervalIntegral.integral_mono_on hr hint
          ((continuous_id.mul continuous_const).intervalIntegrable 0 r)
          fun u hu => mul_le_mul_of_nonneg_left (ha_mono hu.1 hr hu.2) hu.1
    _ = a r * r ^ 2 / 2 := by rw [intervalIntegral.integral_mul_const, integral_id]; ring

lemma avgDrop_nonneg_le (ha_cont : ContinuousOn a (Ici 0))
    (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r) (ha_mono : MonotoneOn a (Ici 0)) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ avgDrop a r ∧ avgDrop a r ≤ r * a r / 2 := by
  obtain ⟨h0, h1⟩ := integral_mul_self_bounds ha_cont ha_nonneg ha_mono hr
  rcases hr.eq_or_lt with rfl | hr'
  · simp [avgDrop]
  · unfold avgDrop
    refine ⟨div_nonneg h0 hr, ?_⟩
    rw [div_le_iff₀ hr']
    calc _ ≤ a r * r ^ 2 / 2 := h1
      _ = r * a r / 2 * r := by ring

lemma avgDrop_hasDerivAt (ha_cont : ContinuousOn a (Ici 0)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (avgDrop a) (a r - avgDrop a r / r) r := by
  have hc : ContinuousOn (fun s => s * a s) (Ioi 0) :=
    (continuousOn_id.mul ha_cont).mono Ioi_subset_Ici_self
  have hF : HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, s * a s) (r * a r) r :=
    intervalIntegral.integral_hasDerivAt_right
      (((continuousOn_id.mul ha_cont).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr.le)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr)
      (hc.continuousAt (Ioi_mem_nhds hr))
  have e : avgDrop a = fun r => (∫ s in (0 : ℝ)..r, s * a s) / r := by
    funext r; rfl
  have := hF.div (hasDerivAt_id' r) hr.ne'
  rw [e]
  refine this.congr_deriv ?_
  field_simp

lemma avgDrop_deriv_ge (ha_cont : ContinuousOn a (Ici 0))
    (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r) (ha_mono : MonotoneOn a (Ici 0)) {r : ℝ} (hr : 0 < r) :
    a r / 2 ≤ a r - avgDrop a r / r := by
  have h := (avgDrop_nonneg_le ha_cont ha_nonneg ha_mono hr.le).2
  have : avgDrop a r / r ≤ a r / 2 := by
    rw [div_le_iff₀ hr]; linarith
  linarith

lemma avgDrop_continuousOn (ha_cont : ContinuousOn a (Ici 0))
    (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r) (ha_mono : MonotoneOn a (Ici 0)) :
    ContinuousOn (avgDrop a) (Ici 0) := by
  intro r hr
  rcases (show (0 : ℝ) ≤ r from hr).eq_or_lt with rfl | hr'
  · have hlim : Tendsto (fun r : ℝ => r * a 1 / 2) (𝓝[Ici 0] 0) (𝓝 0) := by
      have : Tendsto (fun r : ℝ => r * a 1 / 2) (𝓝 0) (𝓝 (0 * a 1 / 2)) :=
        ((continuous_id.mul continuous_const).div_const 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    show Tendsto (avgDrop a) (𝓝[Ici 0] 0) (𝓝 (avgDrop a 0))
    rw [avgDrop_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (avgDrop_nonneg_le ha_cont ha_nonneg ha_mono hs).1
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds one_pos)]
        with s hs hs1
      have h1 := (avgDrop_nonneg_le ha_cont ha_nonneg ha_mono hs).2
      have h2 : a s ≤ a 1 := ha_mono hs (show (1 : ℝ) ∈ Ici 0 from mem_Ici.2 zero_le_one) hs1
      have h3 : (0 : ℝ) ≤ s := hs
      nlinarith
  · exact (avgDrop_hasDerivAt ha_cont hr').continuousAt.continuousWithinAt

lemma avgDrop_monotoneOn (ha_cont : ContinuousOn a (Ici 0))
    (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r) (ha_mono : MonotoneOn a (Ici 0)) :
    MonotoneOn (avgDrop a) (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (avgDrop_continuousOn ha_cont ha_nonneg ha_mono) (f' := fun r => a r - avgDrop a r / r)
  · intro x hx
    rw [interior_Ici] at hx ⊢
    exact (avgDrop_hasDerivAt ha_cont hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (div_nonneg (ha_nonneg x hx.le) two_pos.le).trans
      (avgDrop_deriv_ge ha_cont ha_nonneg ha_mono hx)

lemma exists_avgDrop_eq (ha_cont : ContinuousOn a (Ici 0))
    (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r) (ha_mono : MonotoneOn a (Ici 0))
    (ha_ne : ∃ r, 0 < r ∧ 0 < a r) {y : ℝ} (hy : 0 < y) : ∃ r, 0 < r ∧ avgDrop a r = y := by
  obtain ⟨r₁, hr₁, ha₁⟩ := ha_ne
  have hcont := avgDrop_continuousOn ha_cont ha_nonneg ha_mono
  have hG : MonotoneOn (fun r => avgDrop a r - a r₁ / 2 * r) (Ici r₁) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici r₁)
      (f' := fun r => (a r - avgDrop a r / r) - a r₁ / 2)
    · exact (hcont.mono (Ici_subset_Ici.2 hr₁.le)).sub (continuousOn_const.mul continuousOn_id)
    · intro x hx
      rw [interior_Ici] at hx ⊢
      have := (avgDrop_hasDerivAt ha_cont (hr₁.trans hx)).sub
        ((hasDerivAt_id' x).const_mul (a r₁ / 2))
      exact (this.congr_deriv (by ring)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have h1 := avgDrop_deriv_ge ha_cont ha_nonneg ha_mono (hr₁.trans hx)
      have h2 := ha_mono (show r₁ ∈ Ici 0 from hr₁.le)
        (show x ∈ Ici 0 from (hr₁.trans hx).le) hx.le
      show 0 ≤ a x - avgDrop a x / x - a r₁ / 2
      linarith
  set R := r₁ + 2 * y / a r₁ with hR_def
  have hR : r₁ ≤ R := by
    have : 0 ≤ 2 * y / a r₁ := by positivity
    linarith
  have h := hG (show r₁ ∈ Ici r₁ from mem_Ici.2 le_rfl) (show R ∈ Ici r₁ from hR) hR
  simp only at h
  have hL1 := (avgDrop_nonneg_le ha_cont ha_nonneg ha_mono hr₁.le).1
  have hyR : y ≤ avgDrop a R := by
    have : a r₁ / 2 * R - a r₁ / 2 * r₁ = y := by
      rw [hR_def]; field_simp; ring
    linarith
  obtain ⟨r, ⟨hr0, -⟩, hr⟩ := intermediate_value_Icc (hr₁.le.trans hR)
    (hcont.mono Icc_subset_Ici_self) ⟨by rw [avgDrop_zero]; exact hy.le, hyR⟩
  rcases hr0.eq_or_lt with rfl | h
  · rw [avgDrop_zero] at hr; linarith
  · exact ⟨r, h, hr⟩

end Helpers

section Slope

variable {m m' : ℝ → ℝ}

lemma dslope_zero_eq (hm0 : m 0 = 0) {r : ℝ} (hr : r ≠ 0) : dslope m 0 r = m r / r := by
  rw [dslope_of_ne _ hr, slope_def_field, hm0, sub_zero, sub_zero]

lemma dslope_zero_hasDerivAt (hm : ∀ r, HasDerivAt m (m' r) r) (hm0 : m 0 = 0) {r : ℝ}
    (hr : r ≠ 0) : HasDerivAt (dslope m 0) ((m' r - dslope m 0 r) / r) r := by
  have h1 : HasDerivAt (fun t => m t / t) ((m' r * r - m r * 1) / r ^ 2) r :=
    (hm r).div (hasDerivAt_id' r) hr
  have h2 : dslope m 0 =ᶠ[𝓝 r] fun t => m t / t := by
    filter_upwards [eventually_ne_nhds hr] with t ht
    exact dslope_zero_eq hm0 ht
  rw [dslope_zero_eq hm0 hr]
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  field_simp

lemma dslope_zero_continuous (hm : ∀ r, HasDerivAt m (m' r) r) : Continuous (dslope m 0) := by
  rw [← continuousOn_univ]
  exact (continuousOn_dslope Filter.univ_mem).2
    ⟨fun x _ => (hm x).continuousAt.continuousWithinAt, (hm 0).differentiableAt⟩

/-- Step 2: `∫₀ʳ (m' - c)² ≤ ∫₀ʳ (m' - k)² + r (k r - c)²` when `k' = (m' - k) / s`
(in the application `k s = m s / s`). -/
lemma lintegral_sq_sub_le {k : ℝ → ℝ} (hm'c : Continuous m') (hk : Continuous k)
    (hkd : ∀ t, 0 < t → HasDerivAt k ((m' t - k t) / t) t) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z in Ioo 0 r, ENNReal.ofReal ((m' z - c) ^ 2) ≤
      (∫⁻ z in Ioo 0 r, ENNReal.ofReal ((m' z - k z) ^ 2)) +
        ENNReal.ofReal (r * (k r - c) ^ 2) := by
  rw [lintegral_Ioo_ofReal_eq hr.le (f := fun t => (m' t - c) ^ 2)
      ((hm'c.sub continuous_const).pow 2).continuousOn (fun t _ => sq_nonneg _),
    lintegral_Ioo_ofReal_eq hr.le (f := fun t => (m' t - k t) ^ 2)
      ((hm'c.sub hk).pow 2).continuousOn (fun t _ => sq_nonneg _),
    ← ENNReal.ofReal_add (intervalIntegral.integral_nonneg hr.le fun _ _ => sq_nonneg _)
      (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcont : Continuous fun t => (k t - c) ^ 2 + 2 * (k t - c) * (m' t - k t) := by
    fun_prop
  have hftc : ∫ t in (0 : ℝ)..r, ((k t - c) ^ 2 + 2 * (k t - c) * (m' t - k t)) =
      r * (k r - c) ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le
      (f := fun t => t * (k t - c) ^ 2)]
    · simp
    · exact (continuous_id.mul ((hk.sub continuous_const).pow 2)).continuousOn
    · intro t ht
      have hkt := hkd t ht.1
      have := (hasDerivAt_id' t).mul ((hkt.sub_const c).pow 2)
      refine this.congr_deriv ?_
      have : t ≠ 0 := ht.1.ne'
      simp only [Pi.pow_apply]
      field_simp
      ring
    · exact hcont.intervalIntegrable _ _
  have hsplit : ∫ t in (0 : ℝ)..r, (m' t - c) ^ 2 = (∫ t in (0 : ℝ)..r, (m' t - k t) ^ 2) +
      ∫ t in (0 : ℝ)..r, ((k t - c) ^ 2 + 2 * (k t - c) * (m' t - k t)) := by
    have hc2 : Continuous fun t => (m' t - k t) ^ 2 := by fun_prop
    rw [← intervalIntegral.integral_add (hc2.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
    congr 1
    ext t
    ring
  rw [hsplit, hftc]

end Slope

/-- Consequences of the nonnegativity of the quadratic `B - 2 b d + l b²`. -/
lemma quad_consequences {B d l : ℝ} (h : ∀ b : ℝ, 0 ≤ B - 2 * b * d + l * b ^ 2) :
    0 ≤ B ∧ (l = 0 → d = 0) ∧ (0 < l → d ^ 2 ≤ l * B) := by
  refine ⟨by simpa using h 0, fun hl => ?_, fun hl => ?_⟩
  · by_contra hd
    have e : 2 * ((B + 1) / (2 * d)) * d = B + 1 := by field_simp
    have := h ((B + 1) / (2 * d))
    rw [hl, e] at this
    linarith
  · have e : B - 2 * (d / l) * d + l * (d / l) ^ 2 = B - d ^ 2 / l := by
      field_simp; ring
    have := h (d / l)
    rw [e] at this
    have : d ^ 2 / l ≤ B := by linarith
    rw [div_le_iff₀ hl] at this
    linarith

/-- The final pointwise inequality. -/
lemma final_pointwise {s w a L l d B : ℝ} (hs : 0 < s) (hw : 0 ≤ w) (ha : 0 ≤ a)
    (hl : l = a - L / s) (hl0 : 0 ≤ l) (hB0 : 0 ≤ B) (hd0 : l = 0 → d = 0)
    (hd : 0 < l → d ^ 2 ≤ l * B) :
    w * d ^ 2 + (d / s) ^ 2 / l * (s * w * L) ≤ w * a * B := by
  rcases hl0.eq_or_lt with h | h
  · rw [hd0 h.symm]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      zero_mul, add_zero]
    positivity
  · have hL : L = s * (a - l) := by
      subst hl; field_simp; ring
    have key : w * d ^ 2 + (d / s) ^ 2 / l * (s * w * L) = w * a * (d ^ 2 / l) := by
      rw [hL]; field_simp; ring
    rw [key]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hw ha)
    rw [div_le_iff₀ h]
    linarith [hd h]

section Weight

variable {q : ℝ} {w a : ℝ → ℝ}

/-- Step 1: `w z = ∫_z^∞ q a w`. -/
lemma ofReal_weight_eq (hq : 0 < q) (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r)
    (hw_nonneg : ∀ r, 0 ≤ r → 0 ≤ w r)
    (hw_deriv : ∀ r, 0 < r → HasDerivAt w (-(q * a r * w r)) r)
    (hw_lim : Tendsto w atTop (𝓝 0)) {z : ℝ} (hz : 0 < z) :
    ENNReal.ofReal (w z) = ∫⁻ r in Ioi z, ENNReal.ofReal (q * a r * w r) := by
  have hderiv : ∀ x ∈ Ioi z, HasDerivAt (fun x => -w x) (q * a x * w x) x := fun x hx => by
    have := (hw_deriv x (hz.trans hx)).neg
    rw [neg_neg] at this
    exact this
  have hpos : ∀ x ∈ Ioi z, 0 ≤ q * a x * w x := fun x hx =>
    mul_nonneg (mul_nonneg hq.le (ha_nonneg x (hz.trans hx).le)) (hw_nonneg x (hz.trans hx).le)
  have hcont : ContinuousWithinAt (fun x => -w x) (Ici z) z :=
    (hw_deriv z hz).continuousAt.neg.continuousWithinAt
  have hlim : Tendsto (fun x => -w x) atTop (𝓝 0) := by simpa using hw_lim.neg
  have hint := integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos hlim
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi hpos),
    heq]
  simp

/-- Step 3: Tonelli, `∫_{z>0} w g = ∫_{r>0} q a(r) w(r) ∫_{0<z<r} g`. -/
lemma lintegral_weight_mul (hq : 0 < q) (ha_cont : ContinuousOn a (Ici 0))
    (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r) (hw_cont : ContinuousOn w (Ici 0))
    (hw_nonneg : ∀ r, 0 ≤ r → 0 ≤ w r)
    (hw_deriv : ∀ r, 0 < r → HasDerivAt w (-(q * a r * w r)) r)
    (hw_lim : Tendsto w atTop (𝓝 0)) {g : ℝ → ENNReal}
    (hg : AEMeasurable g (volume.restrict (Ioi 0))) :
    ∫⁻ z in Ioi 0, ENNReal.ofReal (w z) * g z =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (q * a r * w r) * ∫⁻ z in Ioo 0 r, g z := by
  have hρ : AEMeasurable (fun r => ENNReal.ofReal (q * a r * w r)) (volume.restrict (Ioi 0)) :=
    ((((continuousOn_const.mul ha_cont).mul hw_cont).mono Ioi_subset_Ici_self).aemeasurable
      measurableSet_Ioi).ennreal_ofReal
  have := lintegral_swap_lt hg hρ
  simp only [Ioi_inter_Iio] at this
  rw [this]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)
  have hz' : (0 : ℝ) < z := hz
  rw [Ioi_inter_Ioi, sup_of_le_right hz'.le,
    ← ofReal_weight_eq hq ha_nonneg hw_nonneg hw_deriv hw_lim hz', mul_comm]

variable (ha_cont : ContinuousOn a (Ici 0)) (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r)
  (ha_mono : MonotoneOn a (Ici 0)) (hw_cont : ContinuousOn w (Ici 0))
  (hw_nonneg : ∀ r, 0 ≤ r → 0 ≤ w r)
  (hw_deriv : ∀ r, 0 < r → HasDerivAt w (-(q * a r * w r)) r)
include ha_cont hw_deriv

/-- Step 5: `ψ(r) = r w(r) L(r)` satisfies `ψ' = q r a w (1/q - L)`. -/
lemma psi_hasDerivAt (hq : 0 < q) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => r * w r * avgDrop a r)
      (q * a r * w r * r * (1 / q - avgDrop a r)) r := by
  have := ((hasDerivAt_id' r).mul (hw_deriv r hr)).mul (avgDrop_hasDerivAt ha_cont hr)
  refine this.congr_deriv ?_
  have : q ≠ 0 := hq.ne'
  have : r ≠ 0 := hr.ne'
  simp only [Pi.mul_apply]
  field_simp
  ring

include ha_nonneg ha_mono hw_cont hw_nonneg

/-- Step 5, lower part: `∫_0^s q r a w (1/q - L) = s w(s) L(s)` when `L ≤ 1/q` on `(0, s)`. -/
lemma lintegral_lower_tail (hq : 0 < q) {s : ℝ} (hs : 0 < s)
    (hLs : ∀ r ∈ Ioo 0 s, avgDrop a r ≤ 1 / q) :
    ∫⁻ r in Ioo 0 s, ENNReal.ofReal (q * a r * w r * r * (1 / q - avgDrop a r)) =
      ENNReal.ofReal (s * w s * avgDrop a s) := by
  have hLc := avgDrop_continuousOn ha_cont ha_nonneg ha_mono
  rw [lintegral_Ioo_ofReal_deriv hs.le (f := fun r => r * w r * avgDrop a r)]
  · simp
  · exact ((continuousOn_id.mul hw_cont).mul hLc).mono Icc_subset_Ici_self
  · intro t ht
    exact psi_hasDerivAt ha_cont hw_deriv hq ht.1
  · exact ((((continuousOn_const.mul ha_cont).mul hw_cont).mul continuousOn_id).mul
      (continuousOn_const.sub hLc)).mono Icc_subset_Ici_self
  · intro t ht
    have h1 := hLs t ht
    have h2 : 0 ≤ 1 / q - avgDrop a t := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hq.le (ha_nonneg t ht.1.le))
      (hw_nonneg t ht.1.le)) ht.1.le) h2

/-- Step 5, upper part: `∫_s^∞ q r a w (L - 1/q) ≤ s w(s) L(s)` when `L ≥ 1/q` on `(s, ∞)`. -/
lemma lintegral_upper_tail (hq : 0 < q) {s : ℝ} (hs : 0 < s)
    (hLs : ∀ r, s < r → 1 / q ≤ avgDrop a r) :
    ∫⁻ r in Ioi s, ENNReal.ofReal (q * a r * w r * r * (avgDrop a r - 1 / q)) ≤
      ENNReal.ofReal (s * w s * avgDrop a s) := by
  have hLc := avgDrop_continuousOn ha_cont ha_nonneg ha_mono
  have hsub : ∀ R, Icc s R ⊆ Ici 0 := fun R => Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hs.le)
  apply setLIntegral_Ioi_le
  intro R hR
  rw [lintegral_Ioo_ofReal_deriv hR.le (f := fun r => -(r * w r * avgDrop a r))]
  · apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ R * w R * avgDrop a R :=
      mul_nonneg (mul_nonneg (hs.trans hR).le (hw_nonneg R (hs.trans hR).le))
        (avgDrop_nonneg_le ha_cont ha_nonneg ha_mono (hs.trans hR).le).1
    linarith
  · exact (((continuousOn_id.mul hw_cont).mul hLc).neg).mono (hsub R)
  · intro t ht
    exact (psi_hasDerivAt ha_cont hw_deriv hq (hs.trans ht.1)).neg.congr_deriv (by ring)
  · exact ((((continuousOn_const.mul ha_cont).mul hw_cont).mul continuousOn_id).mul
      (hLc.sub continuousOn_const)).mono (hsub R)
  · intro t ht
    have ht0 : 0 < t := hs.trans ht.1
    have h1 := hLs t ht.1
    have h2 : 0 ≤ avgDrop a t - 1 / q := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hq.le (ha_nonneg t ht0.le))
      (hw_nonneg t ht0.le)) ht0.le) h2

end Weight

/-- **Core of Lemma 3.1** (weighted variance bound, combined with the pointwise estimate of
Proposition 4.1). -/
theorem weighted_variance_core {q : ℝ} (hq : 0 < q) {w a m m' B : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Ici 0)) (ha_nonneg : ∀ r, 0 ≤ r → 0 ≤ a r)
    (ha_mono : MonotoneOn a (Ici 0)) (ha_ne : ∃ r, 0 < r ∧ 0 < a r)
    (hw_cont : ContinuousOn w (Ici 0)) (hw_nonneg : ∀ r, 0 ≤ r → 0 ≤ w r)
    (hw_deriv : ∀ r, 0 < r → HasDerivAt w (-(q * a r * w r)) r)
    (hw_lim : Tendsto w atTop (𝓝 0))
    (hm : ∀ r, HasDerivAt m (m' r) r) (hm0 : m 0 = 0) (hm'_cont : Continuous m')
    (hB : ∀ r, 0 < r → ∀ b : ℝ,
      0 ≤ B r - 2 * b * (m' r - m r / r) + (a r - avgDrop a r / r) * b ^ 2) :
    ∃ c : ℝ, ∫⁻ z in Ioi 0, ENNReal.ofReal (w z * (m' z - c) ^ 2) ≤
      ∫⁻ z in Ioi 0, ENNReal.ofReal (w z * a z * B z) := by
  -- Facts about the average logarithmic drop `L = avgDrop a`.
  have hLc : ContinuousOn (avgDrop a) (Ici 0) := avgDrop_continuousOn ha_cont ha_nonneg ha_mono
  have hLd : ∀ r, 0 < r → HasDerivAt (avgDrop a) (a r - avgDrop a r / r) r :=
    fun r hr => avgDrop_hasDerivAt ha_cont hr
  have hL0 : ∀ r, 0 ≤ r → 0 ≤ avgDrop a r :=
    fun r hr => (avgDrop_nonneg_le ha_cont ha_nonneg ha_mono hr).1
  have hL'0 : ∀ r, 0 < r → 0 ≤ a r - avgDrop a r / r := fun r hr =>
    (div_nonneg (ha_nonneg r hr.le) two_pos.le).trans
      (avgDrop_deriv_ge ha_cont ha_nonneg ha_mono hr)
  have hLmono := avgDrop_monotoneOn ha_cont ha_nonneg ha_mono
  obtain ⟨rq, hrq, hLrq⟩ :=
    exists_avgDrop_eq ha_cont ha_nonneg ha_mono ha_ne (one_div_pos.2 hq)
  -- Facts about `k r = m r / r`, extended continuously by `k 0 = m' 0`.
  set k : ℝ → ℝ := dslope m 0 with hk_def
  have hk : Continuous k := dslope_zero_continuous hm
  have hkd : ∀ r, 0 < r → HasDerivAt k ((m' r - k r) / r) r :=
    fun r hr => dslope_zero_hasDerivAt hm hm0 hr.ne'
  have hkr : ∀ r, 0 < r → k r = m r / r := fun r hr => dslope_zero_eq hm0 hr.ne'
  have hQ : ∀ r, 0 < r → 0 ≤ B r ∧ (a r - avgDrop a r / r = 0 → m' r - k r = 0) ∧
      (0 < a r - avgDrop a r / r → (m' r - k r) ^ 2 ≤ (a r - avgDrop a r / r) * B r) := by
    intro r hr
    rw [hkr r hr]
    exact quad_consequences (hB r hr)
  have hu_c : ContinuousOn (fun s => (m' s - k s) / s) (Ioi 0) :=
    ((hm'_cont.sub hk).continuousOn).div continuousOn_id (fun s hs => (mem_Ioi.1 hs).ne')
  have hv_c : ContinuousOn (fun s => a s - avgDrop a s / s) (Ioi 0) :=
    (ha_cont.mono Ioi_subset_Ici_self).sub
      ((hLc.mono Ioi_subset_Ici_self).div continuousOn_id (fun s hs => (mem_Ioi.1 hs).ne'))
  -- The energy density `k'² / L'`.
  obtain ⟨e, he_def⟩ : ∃ e : ℝ → ENNReal,
      e = fun s => ENNReal.ofReal (((m' s - k s) / s) ^ 2 / (a s - avgDrop a s / s)) := ⟨_, rfl⟩
  have he : AEMeasurable e (volume.restrict (Ioi 0)) := by
    rw [he_def]
    exact (((hu_c.pow 2).aemeasurable measurableSet_Ioi).div
      (hv_c.aemeasurable measurableSet_Ioi)).ennreal_ofReal
  -- Cauchy–Schwarz.
  have hCS : ∀ α β, 0 < α → α ≤ β → ENNReal.ofReal ((k β - k α) ^ 2) ≤
      ENNReal.ofReal (avgDrop a β - avgDrop a α) * ∫⁻ x in Ioo α β, e x := by
    intro α β hα hαβ
    have hsub : Icc α β ⊆ Ioi 0 := fun x hx => hα.trans_le hx.1
    rw [he_def]
    exact sq_sub_le_of_hasDerivAt hαβ (fun x hx => hkd x (hsub hx))
      (fun x hx => hLd x (hsub hx)) (hu_c.mono hsub) (hv_c.mono hsub)
      (fun x hx => hL'0 x (hsub hx))
      (fun x hx h => by rw [(hQ x (hsub hx)).2.1 h, zero_div])
  -- The two tail weights.
  obtain ⟨ψm, hψm_def⟩ : ∃ ψ : ℝ → ENNReal,
      ψ = fun r => ENNReal.ofReal (q * a r * w r * r * (1 / q - avgDrop a r)) := ⟨_, rfl⟩
  obtain ⟨ψp, hψp_def⟩ : ∃ ψ : ℝ → ENNReal,
      ψ = fun r => ENNReal.ofReal (q * a r * w r * r * (avgDrop a r - 1 / q)) := ⟨_, rfl⟩
  have hψm : AEMeasurable ψm (volume.restrict (Ioi 0)) := by
    rw [hψm_def]
    exact ((((((continuousOn_const.mul ha_cont).mul hw_cont).mul continuousOn_id).mul
      (continuousOn_const.sub hLc)).mono Ioi_subset_Ici_self).aemeasurable
        measurableSet_Ioi).ennreal_ofReal
  have hψp : AEMeasurable ψp (volume.restrict (Ioi 0)) := by
    rw [hψp_def]
    exact ((((((continuousOn_const.mul ha_cont).mul hw_cont).mul continuousOn_id).mul
      (hLc.sub continuousOn_const)).mono Ioi_subset_Ici_self).aemeasurable
        measurableSet_Ioi).ennreal_ofReal
  have hρ : AEMeasurable (fun r => ENNReal.ofReal (q * a r * w r)) (volume.restrict (Ioi 0)) :=
    ((((continuousOn_const.mul ha_cont).mul hw_cont).mono Ioi_subset_Ici_self).aemeasurable
      measurableSet_Ioi).ennreal_ofReal
  have hpos : ∀ r, 0 < r → 0 ≤ q * a r * w r := fun r hr =>
    mul_nonneg (mul_nonneg hq.le (ha_nonneg r hr.le)) (hw_nonneg r hr.le)
  refine ⟨k rq, ?_⟩
  -- Steps 1–3: Tonelli and the identity on `[0, r]`.
  have hA : ∫⁻ z in Ioi 0, ENNReal.ofReal (w z * (m' z - k rq) ^ 2) ≤
      (∫⁻ z in Ioi 0, ENNReal.ofReal (w z) * ENNReal.ofReal ((m' z - k z) ^ 2)) +
      ∫⁻ r in Ioi 0, ENNReal.ofReal (q * a r * w r) * ENNReal.ofReal (r * (k r - k rq) ^ 2) := by
    have hg1 : AEMeasurable (fun z => ENNReal.ofReal ((m' z - k rq) ^ 2))
        (volume.restrict (Ioi 0)) :=
      ((hm'_cont.sub continuous_const).pow 2).measurable.ennreal_ofReal.aemeasurable
    have hg2 : AEMeasurable (fun z => ENNReal.ofReal ((m' z - k z) ^ 2))
        (volume.restrict (Ioi 0)) :=
      ((hm'_cont.sub hk).pow 2).measurable.ennreal_ofReal.aemeasurable
    have hg3 : AEMeasurable (fun r => ENNReal.ofReal (r * (k r - k rq) ^ 2))
        (volume.restrict (Ioi 0)) :=
      (continuous_id.mul ((hk.sub continuous_const).pow 2)).measurable.ennreal_ofReal.aemeasurable
    calc ∫⁻ z in Ioi 0, ENNReal.ofReal (w z * (m' z - k rq) ^ 2)
        = ∫⁻ z in Ioi 0, ENNReal.ofReal (w z) * ENNReal.ofReal ((m' z - k rq) ^ 2) := by
          refine setLIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)
          exact ENNReal.ofReal_mul (hw_nonneg z (le_of_lt hz))
      _ = ∫⁻ r in Ioi 0, ENNReal.ofReal (q * a r * w r) *
            ∫⁻ z in Ioo 0 r, ENNReal.ofReal ((m' z - k rq) ^ 2) :=
          lintegral_weight_mul hq ha_cont ha_nonneg hw_cont hw_nonneg hw_deriv hw_lim hg1
      _ ≤ ∫⁻ r in Ioi 0, ENNReal.ofReal (q * a r * w r) *
            ((∫⁻ z in Ioo 0 r, ENNReal.ofReal ((m' z - k z) ^ 2)) +
              ENNReal.ofReal (r * (k r - k rq) ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioi (fun r hr => ?_)
          gcongr
          exact lintegral_sq_sub_le hm'_cont hk hkd (k rq) hr
      _ = (∫⁻ r in Ioi 0, ENNReal.ofReal (q * a r * w r) *
            ∫⁻ z in Ioo 0 r, ENNReal.ofReal ((m' z - k z) ^ 2)) +
          ∫⁻ r in Ioi 0, ENNReal.ofReal (q * a r * w r) *
            ENNReal.ofReal (r * (k r - k rq) ^ 2) := by
          simp_rw [mul_add]
          exact lintegral_add_right' _ (hρ.mul hg3)
      _ = _ := by
          congr 1
          exact (lintegral_weight_mul hq ha_cont ha_nonneg hw_cont hw_nonneg hw_deriv hw_lim
            hg2).symm
  -- Steps 4–5: Cauchy–Schwarz, Tonelli and the tail bounds.
  have hT : ∫⁻ r in Ioi 0, ENNReal.ofReal (q * a r * w r) * ENNReal.ofReal (r * (k r - k rq) ^ 2)
      ≤ ∫⁻ s in Ioi 0, e s * ENNReal.ofReal (s * w s * avgDrop a s) := by
    rw [← Ioc_union_Ioi_eq_Ioi hrq.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    gcongr ?_ + ?_
    · calc ∫⁻ r in Ioc 0 rq, ENNReal.ofReal (q * a r * w r) * ENNReal.ofReal (r * (k r - k rq) ^ 2)
          ≤ ∫⁻ r in Ioc 0 rq, ψm r * ∫⁻ s in Ioc 0 rq ∩ Ioi r, e s := by
            refine setLIntegral_mono' measurableSet_Ioc (fun r hr => ?_)
            have hr0 : 0 < r := hr.1
            have h1 := hpos r hr0
            have h2 : 0 ≤ q * a r * w r * r := mul_nonneg h1 hr0.le
            calc ENNReal.ofReal (q * a r * w r) * ENNReal.ofReal (r * (k r - k rq) ^ 2)
                = ENNReal.ofReal (q * a r * w r * r) * ENNReal.ofReal ((k rq - k r) ^ 2) := by
                  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2]
                  congr 1
                  ring
              _ ≤ ENNReal.ofReal (q * a r * w r * r) *
                    (ENNReal.ofReal (avgDrop a rq - avgDrop a r) * ∫⁻ x in Ioo r rq, e x) := by
                  gcongr
                  exact hCS r rq hr0 hr.2
              _ = ψm r * ∫⁻ x in Ioo r rq, e x := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul h2, hLrq, hψm_def]
              _ ≤ ψm r * ∫⁻ s in Ioc 0 rq ∩ Ioi r, e s := by
                  exact mul_le_mul_right
                    (lintegral_mono_set (show Ioo r rq ⊆ Ioc 0 rq ∩ Ioi r from
                      fun x hx => ⟨⟨hr0.trans hx.1, hx.2.le⟩, hx.1⟩)) _
        _ = ∫⁻ s in Ioc 0 rq, e s * ∫⁻ r in Ioc 0 rq ∩ Iio s, ψm r :=
            (lintegral_swap_lt (hψm.mono_set Ioc_subset_Ioi_self)
              (he.mono_set Ioc_subset_Ioi_self)).symm
        _ ≤ ∫⁻ s in Ioc 0 rq, e s * ENNReal.ofReal (s * w s * avgDrop a s) := by
            refine setLIntegral_mono' measurableSet_Ioc (fun s hs => ?_)
            gcongr
            calc ∫⁻ r in Ioc 0 rq ∩ Iio s, ψm r ≤ ∫⁻ r in Ioo 0 s, ψm r :=
                  lintegral_mono_set (show Ioc 0 rq ∩ Iio s ⊆ Ioo 0 s from
                    fun x hx => ⟨hx.1.1, hx.2⟩)
              _ = _ := by
                  rw [hψm_def]
                  exact lintegral_lower_tail ha_cont ha_nonneg ha_mono hw_cont hw_nonneg hw_deriv
                    hq hs.1 (fun r hr => by
                      rw [← hLrq]
                      exact hLmono (mem_Ici.2 hr.1.le) (mem_Ici.2 hrq.le) (hr.2.le.trans hs.2))
    · calc ∫⁻ r in Ioi rq, ENNReal.ofReal (q * a r * w r) * ENNReal.ofReal (r * (k r - k rq) ^ 2)
          ≤ ∫⁻ r in Ioi rq, ψp r * ∫⁻ s in Ioi rq ∩ Iio r, e s := by
            refine setLIntegral_mono' measurableSet_Ioi (fun r hr => ?_)
            have hr' : rq < r := hr
            have hr0 : 0 < r := hrq.trans hr'
            have h1 := hpos r hr0
            have h2 : 0 ≤ q * a r * w r * r := mul_nonneg h1 hr0.le
            calc ENNReal.ofReal (q * a r * w r) * ENNReal.ofReal (r * (k r - k rq) ^ 2)
                = ENNReal.ofReal (q * a r * w r * r) * ENNReal.ofReal ((k r - k rq) ^ 2) := by
                  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2]
                  congr 1
                  ring
              _ ≤ ENNReal.ofReal (q * a r * w r * r) *
                    (ENNReal.ofReal (avgDrop a r - avgDrop a rq) * ∫⁻ x in Ioo rq r, e x) := by
                  gcongr
                  exact hCS rq r hrq hr'.le
              _ = ψp r * ∫⁻ x in Ioo rq r, e x := by
                  rw [← mul_assoc, ← ENNReal.ofReal_mul h2, hLrq, hψp_def]
              _ = ψp r * ∫⁻ s in Ioi rq ∩ Iio r, e s := by rw [Ioi_inter_Iio]
        _ = ∫⁻ s in Ioi rq, e s * ∫⁻ r in Ioi rq ∩ Ioi s, ψp r :=
            lintegral_swap_lt (he.mono_set (Ioi_subset_Ioi hrq.le))
              (hψp.mono_set (Ioi_subset_Ioi hrq.le))
        _ ≤ ∫⁻ s in Ioi rq, e s * ENNReal.ofReal (s * w s * avgDrop a s) := by
            refine setLIntegral_mono' measurableSet_Ioi (fun s hs => ?_)
            have hs' : rq < s := hs
            gcongr
            calc ∫⁻ r in Ioi rq ∩ Ioi s, ψp r ≤ ∫⁻ r in Ioi s, ψp r :=
                  lintegral_mono_set inter_subset_right
              _ ≤ _ := by
                  rw [hψp_def]
                  exact lintegral_upper_tail ha_cont ha_nonneg ha_mono hw_cont hw_nonneg hw_deriv
                    hq (hrq.trans hs') (fun r hr => by
                      rw [← hLrq]
                      exact hLmono (mem_Ici.2 hrq.le) (mem_Ici.2 (hrq.trans (hs'.trans hr)).le)
                        (hs'.trans hr).le)
  -- Step 6: assemble.
  have hmeas : AEMeasurable (fun s => ENNReal.ofReal (w s) * ENNReal.ofReal ((m' s - k s) ^ 2))
      (volume.restrict (Ioi 0)) :=
    ((hw_cont.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi).ennreal_ofReal.mul
      ((hm'_cont.sub hk).pow 2).measurable.ennreal_ofReal.aemeasurable
  calc ∫⁻ z in Ioi 0, ENNReal.ofReal (w z * (m' z - k rq) ^ 2)
      ≤ (∫⁻ z in Ioi 0, ENNReal.ofReal (w z) * ENNReal.ofReal ((m' z - k z) ^ 2)) +
        ∫⁻ r in Ioi 0, ENNReal.ofReal (q * a r * w r) * ENNReal.ofReal (r * (k r - k rq) ^ 2) := hA
    _ ≤ (∫⁻ z in Ioi 0, ENNReal.ofReal (w z) * ENNReal.ofReal ((m' z - k z) ^ 2)) +
        ∫⁻ s in Ioi 0, e s * ENNReal.ofReal (s * w s * avgDrop a s) := by gcongr
    _ = ∫⁻ s in Ioi 0, (ENNReal.ofReal (w s) * ENNReal.ofReal ((m' s - k s) ^ 2) +
        e s * ENNReal.ofReal (s * w s * avgDrop a s)) := (lintegral_add_left' hmeas _).symm
    _ ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal (w s * a s * B s) := by
        refine setLIntegral_mono' measurableSet_Ioi (fun s hs => ?_)
        have hs0 : 0 < s := hs
        obtain ⟨hB0, hd0, hd⟩ := hQ s hs0
        have hws := hw_nonneg s hs0.le
        have hl0 := hL'0 s hs0
        have hq0 : 0 ≤ ((m' s - k s) / s) ^ 2 / (a s - avgDrop a s / s) :=
          div_nonneg (sq_nonneg _) hl0
        rw [he_def, ← ENNReal.ofReal_mul hws, ← ENNReal.ofReal_mul hq0,
          ← ENNReal.ofReal_add (mul_nonneg hws (sq_nonneg _))
            (mul_nonneg hq0 (mul_nonneg (mul_nonneg hs0.le hws) (hL0 s hs0.le)))]
        apply ENNReal.ofReal_le_ofReal
        exact final_pointwise hs0 hws (ha_nonneg s hs0.le) rfl hl0 hB0 hd0 hd

end BNT
