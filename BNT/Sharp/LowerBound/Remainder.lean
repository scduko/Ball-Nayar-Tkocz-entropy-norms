/-
# Integrating the remainder of Lemma 6.2

For a nice density `G` with marginal `p`, `P = p(0)`, `Φ = G(0)` and logarithmic drop
`x(r) = log (P / p(r))`, Lemma 6.2 bounds the quadratic form of Proposition 4.1 from below by
`c (P² / Φ²) x² / r` as long as `x ≤ 1/2`. We cut this remainder off continuously,
`ρ(r) = c (P² / Φ²) ψ(x(r)) / r` with `ψ(x) = (min x (1/2 - x))₊²` (`BNT.Sharp.dropRemainder`),
so that it is a remainder at every radius, and integrate it as in (5.7): if `p` is a probability
density then, using `1/r ≥ 2 p(r)` and the change of variables `x = x(r)`, `dx = a dr`,
`2 ∫_0^∞ p^q a ρ ≥ 4 c (P^{q+3} / Φ²) ∫_0^∞ e^{-(1+q) x} ψ(x) dx
  ≥ c e^{-1/4} P^{q+3} / (48 Φ² (1 + q)³)`,
where the last step keeps only `0 ≤ x ≤ 1/(4 (1 + q))`.
-/
import BNT.Sharp.SmallDrop
import BNT.Deficit.Integrated
import BNT.Deficit.VarGapRemainder

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace Sharp

/-! ### The cut-off `ψ` -/

/-- The cut-off `ψ(x) = (min x (1/2 - x))₊²`: it equals `x²` on `[0, 1/4]`, is at most `x²`
everywhere, and vanishes for `x ≥ 1/2`. -/
noncomputable def hat (x : ℝ) : ℝ := (max 0 (min x (1 / 2 - x))) ^ 2

lemma hat_nonneg (x : ℝ) : 0 ≤ hat x := sq_nonneg _

lemma hat_le_sq (x : ℝ) : hat x ≤ x ^ 2 := by
  unfold hat
  rcases le_total 0 x with hx | hx
  · exact pow_le_pow_left₀ (le_max_left _ _) (max_le hx (min_le_left _ _)) 2
  · rw [max_eq_left ((min_le_left _ _).trans hx), zero_pow two_ne_zero]
    exact sq_nonneg x

lemma hat_eq_zero {x : ℝ} (hx : 1 / 2 ≤ x) : hat x = 0 := by
  unfold hat
  rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
  norm_num

lemma hat_eq_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 4) : hat x = x ^ 2 := by
  unfold hat
  rw [min_eq_left (by linarith), max_eq_right h0]

lemma continuous_hat : Continuous hat := by
  unfold hat
  fun_prop

/-! ### An antiderivative of `e^{-k x} ψ(x)` -/

lemma continuous_exp_mul_hat (k : ℝ) : Continuous fun s => Real.exp (-(k * s)) * hat s :=
  (Real.continuous_exp.comp (by fun_prop)).mul continuous_hat

/-- `A(x) = ∫_0^x e^{-k s} ψ(s) ds`. -/
noncomputable def hatAnti (k x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.exp (-(k * s)) * hat s

lemma hasDerivAt_hatAnti (k x : ℝ) :
    HasDerivAt (hatAnti k) (Real.exp (-(k * x)) * hat x) x :=
  ((continuous_exp_mul_hat k).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma hatAnti_zero (k : ℝ) : hatAnti k 0 = 0 := intervalIntegral.integral_same

/-- `A` is constant on `[1/2, ∞)`. -/
lemma hatAnti_of_ge (k : ℝ) {x : ℝ} (hx : 1 / 2 ≤ x) : hatAnti k x = hatAnti k (1 / 2) := by
  have hc := continuous_exp_mul_hat k
  unfold hatAnti
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h0 : ∫ s in (1 / 2 : ℝ)..x, Real.exp (-(k * s)) * hat s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro s hs
      rw [uIcc_of_le hx] at hs
      simp [hat_eq_zero hs.1]
  rw [h0, add_zero]

/-- `∫_0^{1/2} e^{-k x} ψ(x) dx ≥ ∫_0^{1/(4k)} e^{-1/4} x² dx = e^{-1/4} / (192 k³)`. -/
lemma le_hatAnti {k : ℝ} (hk : 1 ≤ k) :
    Real.exp (-(1 / 4)) / (192 * k ^ 3) ≤ hatAnti k (1 / 2) := by
  have hk0 : 0 < k := by linarith
  have hc := continuous_exp_mul_hat k
  set x₀ : ℝ := 1 / (4 * k) with hx₀
  have hx₀0 : 0 ≤ x₀ := by positivity
  have hx₀4 : x₀ ≤ 1 / 4 := by
    rw [hx₀, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hnn : ∀ s, 0 ≤ Real.exp (-(k * s)) * hat s :=
    fun s => mul_nonneg (Real.exp_pos _).le (hat_nonneg s)
  unfold hatAnti
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x₀)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h2 : 0 ≤ ∫ s in x₀..(1 / 2), Real.exp (-(k * s)) * hat s :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ => hnn s
  have h1 : ∫ s in (0 : ℝ)..x₀, Real.exp (-(1 / 4)) * s ^ 2 ≤
      ∫ s in (0 : ℝ)..x₀, Real.exp (-(k * s)) * hat s := by
    refine intervalIntegral.integral_mono_on hx₀0
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (-(1 / 4)) * s ^ 2).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun s hs => ?_
    rw [hat_eq_sq hs.1 (hs.2.trans hx₀4)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg s)
    have : k * s ≤ k * x₀ := mul_le_mul_of_nonneg_left hs.2 hk0.le
    have e : k * x₀ = 1 / 4 := by rw [hx₀]; field_simp
    linarith
  have e : ∫ s in (0 : ℝ)..x₀, Real.exp (-(1 / 4)) * s ^ 2 =
      Real.exp (-(1 / 4)) / (192 * k ^ 3) := by
    have e3 : ∫ s in (0 : ℝ)..x₀, s ^ 2 = x₀ ^ 3 / 3 := by
      rw [integral_pow]
      norm_num
    rw [intervalIntegral.integral_const_mul, e3, hx₀, div_pow]
    field_simp
    norm_num
  linarith

/-! ### The remainder -/

/-- The remainder of Lemma 6.2, cut off continuously at the logarithmic drop `x = 1/2`:
`c (p(0)² / G(0)²) ψ(x) / r`, where `x = log (p(0)/p(r))`. -/
noncomputable def dropRemainder (c : ℝ) (G : ℝ × ℝ → ℝ) (r : ℝ) : ℝ :=
  c * (secMoment G 0 0 ^ 2 / G 0 ^ 2) *
    hat (Real.log (secMoment G 0 0 / secMoment G 0 r)) / r

lemma dropRemainder_nonneg {c : ℝ} (hc : 0 ≤ c) (G : ℝ × ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ dropRemainder c G r := by
  unfold dropRemainder
  have := hat_nonneg (Real.log (secMoment G 0 0 / secMoment G 0 r))
  positivity

lemma continuousOn_dropRemainder (c : ℝ) {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G) :
    ContinuousOn (dropRemainder c G) (Ioi 0) := by
  have hp : Continuous (secMoment G 0) := (hG.differentiable_secMoment (by norm_num)).continuous
  have hpos := hG.secMoment_zero_pos
  have hx : Continuous fun r => Real.log (secMoment G 0 0 / secMoment G 0 r) :=
    (continuous_const.div hp fun z => (hpos z).ne').log fun z =>
      (div_pos (hpos 0) (hpos z)).ne'
  unfold dropRemainder
  refine ContinuousOn.div (Continuous.continuousOn ?_) continuousOn_id fun r hr => ?_
  · exact continuous_const.mul (continuous_hat.comp hx)
  · exact (mem_Ioi.mp hr).ne'

/-- The cut-off remainder is a remainder in Proposition 4.1 at every radius, given the bound of
Lemma 6.2 for small drops. -/
lemma dropRemainder_le_localForm {c : ℝ} (hc : 0 ≤ c) {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G)
    (hsd : ∀ r : ℝ, 0 < r → Real.log (secMoment G 0 0 / secMoment G 0 r) ≤ 1 / 2 → ∀ b : ℝ,
      c * (secMoment G 0 0 ^ 2 / G 0 ^ 2) *
        Real.log (secMoment G 0 0 / secMoment G 0 r) ^ 2 / r ≤
        localForm (secMoment G 0) (secMoment G 1) (secMoment G 2) r b)
    {r : ℝ} (hr : 0 < r) (b : ℝ) :
    dropRemainder c G r ≤ localForm (secMoment G 0) (secMoment G 1) (secMoment G 2) r b := by
  rcases le_or_gt (Real.log (secMoment G 0 0 / secMoment G 0 r)) (1 / 2) with hx | hx
  · refine le_trans ?_ (hsd r hr hx b)
    unfold dropRemainder
    have := hat_le_sq (Real.log (secMoment G 0 0 / secMoment G 0 r))
    gcongr
  · have h0 : dropRemainder c G r = 0 := by
      unfold dropRemainder
      rw [hat_eq_zero hx.le, mul_zero, zero_div]
    rw [h0]
    exact local_bound hG hr b

/-! ### The integrated remainder -/

/-- The remainder of Lemma 6.2 integrated in (5.7):
`2 ∫_0^∞ p^q a ρ ≥ c e^{-1/4} P^{q+3} / (48 Φ² (1 + q)³)`. -/
theorem integrated_dropRemainder {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G)
    (hS : SectionData (secMoment G 0) (secMoment G 1) (secMoment G 2))
    (h1 : ∫ z, secMoment G 0 z = 1) {q : ℝ} (hq : 0 < q) {c : ℝ} (hc : 0 ≤ c)
    (hB : ∀ r : ℝ, 0 < r → ∀ b : ℝ, dropRemainder c G r ≤
      localForm (secMoment G 0) (secMoment G 1) (secMoment G 2) r b) :
    c * Real.exp (-(1 / 4)) * secMoment G 0 0 ^ (q + 3) / (48 * G 0 ^ 2 * (1 + q) ^ 3) ≤
      2 * ∫ r in Ioi 0, secMoment G 0 r ^ q * logSlope (secMoment G 0) r *
        dropRemainder c G r := by
  set p := secMoment G 0 with hp_def
  set P₁ := secMoment G 1 with hP₁_def
  set P₂ := secMoment G 2 with hP₂_def
  set P := p 0 with hP_def
  set Φ := G 0 with hΦ_def
  have hk : 1 ≤ 1 + q := by linarith
  have hk0 : 0 < 1 + q := by linarith
  have hP : 0 < P := hG.secMoment_zero_pos 0
  have hΦ : 0 < Φ := hG.pos 0
  have hpos : ∀ z, 0 < p z := hG.secMoment_zero_pos
  have ha_nn : ∀ r, 0 ≤ r → 0 ≤ logSlope p r :=
    fun r hr => hG.logSlope_secMoment_zero_nonneg hr
  have hpint : Integrable p := by simpa using hS.integrable_mul (PolyBd.const 1) measurable_const
  -- The logarithmic drop `x(r) = log (P / p r)`.
  set X : ℝ → ℝ := fun r => Real.log (P / p r) with hX
  have hXd : ∀ r, HasDerivAt X (logSlope p r) r := by
    intro r
    have h := ((hasDerivAt_const r P).div (hS.hasDerivAt_p r) (hpos r).ne').log
      (div_pos hP (hpos r)).ne'
    simp only [Pi.div_apply] at h
    convert h using 1
    unfold logSlope
    have := hpos r
    field_simp
    ring
  have hX0 : X 0 = 0 := by
    show Real.log (P / P) = 0
    rw [div_self hP.ne', Real.log_one]
  have hXtop : Tendsto X atTop atTop := by
    have h1 : Tendsto p atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hS.tendsto_atTop, Eventually.of_forall hpos⟩
    have h2 := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop hP
    refine Real.tendsto_log_atTop.comp (h2.congr fun r => ?_)
    simp [div_eq_mul_inv]
  -- The change of variables `x = X r`.
  set ψ : ℝ → ℝ := fun r => Real.exp (-((1 + q) * X r)) * hat (X r) * logSlope p r with hψ
  have hψnn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ ψ r := fun r hr =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (hat_nonneg _)) (ha_nn r (le_of_lt hr))
  have hψint : ∫ r in Ioi 0, ψ r = hatAnti (1 + q) (1 / 2) := by
    have hd : ∀ r, HasDerivAt (fun r => hatAnti (1 + q) (X r)) (ψ r) r :=
      fun r => (hasDerivAt_hatAnti (1 + q) (X r)).comp r (hXd r)
    have hcont : ContinuousWithinAt (fun r => hatAnti (1 + q) (X r)) (Ici 0) 0 :=
      (hd 0).continuousAt.continuousWithinAt
    have hlim : Tendsto (fun r => hatAnti (1 + q) (X r)) atTop (𝓝 (hatAnti (1 + q) (1 / 2))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hXtop.eventually_ge_atTop (1 / 2)] with r hr
      exact (hatAnti_of_ge (1 + q) hr).symm
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont (fun r _ => hd r) hψnn hlim, hX0,
      hatAnti_zero, sub_zero]
  -- Pointwise comparison on `(0, ∞)`.
  have hpt : ∀ r ∈ Ioi (0 : ℝ), 2 * c * (P ^ (q + 3) / Φ ^ 2) * ψ r ≤
      p r ^ q * logSlope p r * dropRemainder c G r := by
    intro r hr
    have hr : 0 < r := hr
    have hpr := hpos r
    have ha := ha_nn r hr.le
    have h2 : 2 * r * p r ≤ 1 :=
      two_mul_mul_le_one hG.isLogConcave_secMoment_zero hG.secMoment_zero_even hpint h1 hr.le
    have hexp : P ^ (q + 1) * Real.exp (-((1 + q) * X r)) = p r ^ q * p r := by
      have e1 : P * Real.exp (-X r) = p r := by
        simp only [hX]
        rw [Real.exp_neg, Real.exp_log (div_pos hP hpr)]
        field_simp
      rw [show -((1 + q) * X r) = (-X r) * (q + 1) by ring, Real.exp_mul,
        ← Real.mul_rpow hP.le (Real.exp_pos _).le, e1, Real.rpow_add_one hpr.ne']
    have hP3 : P ^ (q + 3) = P ^ (q + 1) * P ^ 2 := by
      rw [show q + 3 = (q + 1) + ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add_natCast hP.ne']
    have hkey : 2 * p r ≤ 1 / r := by
      rw [le_div_iff₀ hr]
      linarith
    have hnn : 0 ≤ c * (P ^ 2 / Φ ^ 2) * hat (X r) * logSlope p r * p r ^ q :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc (by positivity)) (hat_nonneg _)) ha)
        (Real.rpow_pos_of_pos hpr q).le
    calc 2 * c * (P ^ (q + 3) / Φ ^ 2) * ψ r =
          c * (P ^ 2 / Φ ^ 2) * hat (X r) * logSlope p r *
            (P ^ (q + 1) * Real.exp (-((1 + q) * X r))) * 2 := by
          simp only [hψ]; rw [hP3]; ring
      _ = c * (P ^ 2 / Φ ^ 2) * hat (X r) * logSlope p r * p r ^ q * (2 * p r) := by
          rw [hexp]; ring
      _ ≤ c * (P ^ 2 / Φ ^ 2) * hat (X r) * logSlope p r * p r ^ q * (1 / r) :=
          mul_le_mul_of_nonneg_left hkey hnn
      _ = p r ^ q * logSlope p r * dropRemainder c G r := by
          simp only [dropRemainder, hX]; ring
  -- Integrability of the right-hand side, from `0 ≤ ρ ≤ B`.
  have hρle : ∀ r, 0 < r → dropRemainder c G r ≤ momSlope p P₁ P₂ r := by
    intro r hr
    simpa [localForm] using hB r hr 0
  have hbound : Integrable (fun r => p r ^ q * (logSlope p r * momSlope p P₁ P₂ r)) :=
    hS.integrable_rpow_mul hq (hS.polyBd_logSlope.mul hS.polyBd_momSlope)
      (hS.measurable_logSlope.mul hS.measurable_momSlope)
  have hRint : IntegrableOn (fun r => p r ^ q * logSlope p r * dropRemainder c G r)
      (Ioi 0) := by
    refine Integrable.mono' hbound.integrableOn ?_ ?_
    · have hρm : AEStronglyMeasurable (dropRemainder c G) (volume.restrict (Ioi 0)) :=
        (continuousOn_dropRemainder c hG).aestronglyMeasurable measurableSet_Ioi
      exact ((hS.measurable_p.pow_const q).mul hS.measurable_logSlope).aestronglyMeasurable.mul hρm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr : 0 < r := hr
      have ha := ha_nn r hr.le
      have hpq := (Real.rpow_pos_of_pos (hpos r) q).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hpq ha)
        (dropRemainder_nonneg hc G hr)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hρle r hr) ha) hpq
  -- Conclusion.
  have hmono : ∫ r in Ioi 0, 2 * c * (P ^ (q + 3) / Φ ^ 2) * ψ r ≤
      ∫ r in Ioi 0, p r ^ q * logSlope p r * dropRemainder c G r := by
    refine integral_mono_of_nonneg ?_ hRint ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
      exact mul_nonneg (by positivity) (hψnn r hr)
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hpt)
  rw [integral_const_mul, hψint] at hmono
  have hA := le_hatAnti hk
  have hcoef : 0 ≤ 2 * c * (P ^ (q + 3) / Φ ^ 2) := by positivity
  have e : c * Real.exp (-(1 / 4)) * P ^ (q + 3) / (48 * Φ ^ 2 * (1 + q) ^ 3) =
      2 * (2 * c * (P ^ (q + 3) / Φ ^ 2) * (Real.exp (-(1 / 4)) / (192 * (1 + q) ^ 3))) := by
    field_simp
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hA hcoef
  linarith

end Sharp

end BNT
