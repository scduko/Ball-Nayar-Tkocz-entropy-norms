/-
# Integrating the remainder (5.7)

For a nice density `G` whose marginal `p` is a probability density, with `P = p(0)` and
`Φ = G(0)`:
`2 ∫_0^∞ p^q a (x - 3/2)₊ v / r ≥ P^{q+3} e^{-3(q+3)/2} / (3 Φ² (q+3)²)`.
This uses `v(r) ≥ p(r)² / (12 Φ²)` (from (5.9), since `G ≤ Φ`), `1/r ≥ 2 p(r)`, and the change of
variables `x = log (P / p(r))`, `dx = a dr`, done here with an explicit antiderivative.
-/
import BNT.Deficit.LocalRemainder
import BNT.Deficit.DensityBounds
import BNT.VarGap

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace Integ

/-! ### An antiderivative of `e^{-k x} (x - 3/2)₊` -/

/-- `-e^{-k s} ((s - 3/2)/k + 1/k²)`, an antiderivative of `e^{-k s} (s - 3/2)`. -/
noncomputable def antiTail (k s : ℝ) : ℝ :=
  -(Real.exp (-(k * s)) * ((s - 3 / 2) / k + 1 / k ^ 2))

/-- An antiderivative of `e^{-k t} (t - 3/2)₊`: `antiTail k` frozen at `3/2` for `t ≤ 3/2`. -/
noncomputable def antiPos (k t : ℝ) : ℝ := antiTail k (max t (3 / 2))

lemma hasDerivAt_antiTail {k : ℝ} (hk : k ≠ 0) (s : ℝ) :
    HasDerivAt (antiTail k) (Real.exp (-(k * s)) * (s - 3 / 2)) s := by
  have h1 : HasDerivAt (fun s => Real.exp (-(k * s))) (Real.exp (-(k * s)) * -(k * 1)) s :=
    ((hasDerivAt_id' s).const_mul k).neg.exp
  have h2 : HasDerivAt (fun s => (s - 3 / 2) / k + 1 / k ^ 2) (1 / k) s :=
    (((hasDerivAt_id' s).sub_const (3 / 2)).div_const k).add_const _
  have := (h1.mul h2).neg
  unfold antiTail
  convert this using 1
  field_simp
  ring

lemma hasDerivAt_antiPos {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (antiPos k) (Real.exp (-(k * t)) * max (t - 3 / 2) 0) t := by
  rcases lt_trichotomy t (3 / 2) with ht | ht | ht
  · have hev : (fun _ => antiTail k (3 / 2)) =ᶠ[𝓝 t] antiPos k := by
      filter_upwards [Iio_mem_nhds ht] with y hy
      simp [antiPos, max_eq_right (le_of_lt (show y < 3 / 2 from hy))]
    rw [max_eq_right (by linarith : t - 3 / 2 ≤ 0), mul_zero]
    exact (hasDerivAt_const t _).congr_of_eventuallyEq hev.symm
  · subst ht
    rw [sub_self, max_self, mul_zero]
    have hL : HasDerivWithinAt (antiPos k) 0 (Iic (3 / 2)) (3 / 2) :=
      (hasDerivAt_const ((3 : ℝ) / 2) (antiTail k (3 / 2))).hasDerivWithinAt.congr
        (fun y hy => by simp [antiPos, max_eq_right (show y ≤ 3 / 2 from hy)])
        (by simp [antiPos])
    have hR : HasDerivWithinAt (antiPos k) 0 (Ici (3 / 2)) (3 / 2) := by
      have := (hasDerivAt_antiTail hk (3 / 2)).hasDerivWithinAt (s := Ici (3 / 2))
      rw [sub_self, mul_zero] at this
      exact this.congr (fun y hy => by simp [antiPos, max_eq_left (show 3 / 2 ≤ y from hy)])
        (by simp [antiPos])
    have := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have hev : antiTail k =ᶠ[𝓝 t] antiPos k := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      simp [antiPos, max_eq_left (le_of_lt (show 3 / 2 < y from hy))]
    rw [max_eq_left (by linarith : 0 ≤ t - 3 / 2)]
    exact (hasDerivAt_antiTail hk t).congr_of_eventuallyEq hev.symm

lemma tendsto_antiTail {k : ℝ} (hk : 0 < k) : Tendsto (antiTail k) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 k hk
  have := ((h1.div_const k).add (h0.mul_const (1 / k ^ 2 - 3 / 2 / k))).neg
  simp only [zero_div, zero_mul, add_zero, neg_zero] at this
  refine this.congr' ?_
  filter_upwards with s
  simp only [antiTail, Real.rpow_one, Real.rpow_zero, neg_mul]
  ring

lemma tendsto_antiPos {k : ℝ} (hk : 0 < k) : Tendsto (antiPos k) atTop (𝓝 0) := by
  refine (tendsto_antiTail hk).congr' ?_
  filter_upwards [eventually_ge_atTop (3 / 2)] with t ht
  simp [antiPos, max_eq_left ht]

lemma antiPos_zero (k : ℝ) : antiPos k 0 = -(Real.exp (-(k * (3 / 2))) / k ^ 2) := by
  rw [antiPos, max_eq_right (by norm_num), antiTail]
  ring

/-! ### Pointwise bounds -/

/-- An even log-concave function is maximal at the origin. -/
lemma le_apply_zero {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G) (x : ℝ × ℝ) :
    G x ≤ G 0 := by
  have h := hG.logConcave.2 x (-x) (1 / 2) (by norm_num) (by norm_num)
  rw [hG.even x, ← Real.rpow_add (hG.pos x)] at h
  have e : ((1 : ℝ) - 1 / 2) • x + (1 / 2 : ℝ) • -x = 0 := by
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
    norm_num
  rw [e] at h
  norm_num at h
  exact h

/-- (5.9) for the section at `r`: `M(r) ≥ p(r)³ / (12 Φ²)`. -/
lemma cube_div_le_centMoment {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G) (r : ℝ) :
    secMoment G 0 r ^ 3 / (12 * G 0 ^ 2) ≤
      centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) r := by
  have hp := hG.secMoment_zero_pos r
  obtain ⟨m, hm⟩ : ∃ m, m = secMoment G 1 r / secMoment G 0 r := ⟨_, rfl⟩
  have i2 : Integrable (fun y => y ^ 2 * G (r, y)) := hG.integrable_pow_mul 2 r
  have i1 : Integrable (fun y => 2 * m * (y ^ 1 * G (r, y))) :=
    (hG.integrable_pow_mul 1 r).const_mul _
  have i0 : Integrable (fun y => m ^ 2 * (y ^ 0 * G (r, y))) :=
    (hG.integrable_pow_mul 0 r).const_mul _
  have hfun : (fun y => (y - m) ^ 2 * G (r, y)) = fun y =>
      (y ^ 2 * G (r, y) - 2 * m * (y ^ 1 * G (r, y))) + m ^ 2 * (y ^ 0 * G (r, y)) := by
    funext y; ring
  have i21 : Integrable (fun y => y ^ 2 * G (r, y) - 2 * m * (y ^ 1 * G (r, y))) := i2.sub i1
  have hint2 : Integrable (fun y => (y - m) ^ 2 * G (r, y)) := by
    rw [hfun]; exact i21.add i0
  have hval : ∫ y, (y - m) ^ 2 * G (r, y) =
      centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) r := by
    rw [hfun, integral_add i21 i0, integral_sub i2 i1, integral_const_mul,
      integral_const_mul]
    change secMoment G 2 r - 2 * m * secMoment G 1 r + m ^ 2 * secMoment G 0 r = _
    unfold centMoment
    rw [hm]
    field_simp
    ring
  have hg : Integrable (fun y => G (r, y)) := by simpa using hG.integrable_pow_mul 0 r
  have h := moment_ge_of_le m (hG.pos 0) (fun y => (hG.pos _).le) (fun y => le_apply_zero hG _)
    hg hint2
  have he : ∫ y, G (r, y) = secMoment G 0 r := by simp [secMoment]
  rwa [hval, he] at h

end Integ

theorem integrated_remainder {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G)
    (hS : SectionData (secMoment G 0) (secMoment G 1) (secMoment G 2))
    (h1 : ∫ z, secMoment G 0 z = 1) {q : ℝ} (hq : 0 < q) :
    secMoment G 0 0 ^ (q + 3) * Real.exp (-(3 * (q + 3) / 2)) / (3 * G 0 ^ 2 * (q + 3) ^ 2) ≤
      2 * ∫ r in Ioi 0, secMoment G 0 r ^ q * logSlope (secMoment G 0) r *
        localRemainder (secMoment G 0) (secMoment G 1) (secMoment G 2) r := by
  set p := secMoment G 0 with hp_def
  set P₁ := secMoment G 1 with hP₁_def
  set P₂ := secMoment G 2 with hP₂_def
  set P := p 0 with hP_def
  set Φ := G 0 with hΦ_def
  have hk : 0 < q + 3 := by linarith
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
  set ψ : ℝ → ℝ := fun r => Real.exp (-((q + 3) * X r)) * max (X r - 3 / 2) 0 * logSlope p r
    with hψ
  have hψnn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ ψ r := fun r hr =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _)) (ha_nn r (le_of_lt hr))
  have hψint : ∫ r in Ioi 0, ψ r = Real.exp (-((q + 3) * (3 / 2))) / (q + 3) ^ 2 := by
    have hd : ∀ r, HasDerivAt (fun r => Integ.antiPos (q + 3) (X r)) (ψ r) r :=
      fun r => (Integ.hasDerivAt_antiPos hk.ne' (X r)).comp r (hXd r)
    have hcont : ContinuousWithinAt (fun r => Integ.antiPos (q + 3) (X r)) (Ici 0) 0 :=
      (hd 0).continuousAt.continuousWithinAt
    have hlim : Tendsto (fun r => Integ.antiPos (q + 3) (X r)) atTop (𝓝 0) :=
      (Integ.tendsto_antiPos hk).comp hXtop
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont (fun r _ => hd r) hψnn hlim, hX0,
      Integ.antiPos_zero]
    ring
  -- Pointwise comparison on `(0, ∞)`.
  have hpt : ∀ r ∈ Ioi (0 : ℝ), P ^ (q + 3) / (6 * Φ ^ 2) * ψ r ≤
      p r ^ q * logSlope p r * localRemainder p P₁ P₂ r := by
    intro r hr
    have hr : 0 < r := hr
    have hpr := hpos r
    have ha := ha_nn r hr.le
    have hM := Integ.cube_div_le_centMoment hG r
    have h2 : 2 * r * p r ≤ 1 :=
      two_mul_mul_le_one hG.isLogConcave_secMoment_zero hG.secMoment_zero_even hpint h1 hr.le
    have hexp : P ^ (q + 3) * Real.exp (-((q + 3) * X r)) = p r ^ q * p r ^ 3 := by
      have e1 : P * Real.exp (-X r) = p r := by
        simp only [hX]
        rw [Real.exp_neg, Real.exp_log (div_pos hP hpr)]
        field_simp
      rw [show -((q + 3) * X r) = (-X r) * (q + 3) by ring, Real.exp_mul,
        ← Real.mul_rpow hP.le (Real.exp_pos _).le, e1,
        show q + 3 = q + ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_add_natCast hpr.ne']
    have hkey : p r ^ 3 / (6 * Φ ^ 2) ≤ centMoment p P₁ P₂ r / p r / r := by
      rw [div_div, le_div_iff₀ (mul_pos hpr hr)]
      calc p r ^ 3 / (6 * Φ ^ 2) * (p r * r) = p r ^ 3 / (12 * Φ ^ 2) * (2 * r * p r) := by
            field_simp; ring
        _ ≤ p r ^ 3 / (12 * Φ ^ 2) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ centMoment p P₁ P₂ r := by rw [mul_one]; exact hM
    have hnn : 0 ≤ p r ^ q * logSlope p r * max (X r - 3 / 2) 0 :=
      mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hpr q).le ha) (le_max_right _ _)
    calc P ^ (q + 3) / (6 * Φ ^ 2) * ψ r =
          (P ^ (q + 3) * Real.exp (-((q + 3) * X r))) * max (X r - 3 / 2) 0 * logSlope p r /
            (6 * Φ ^ 2) := by
          simp only [hψ]; ring
      _ = (p r ^ q * logSlope p r * max (X r - 3 / 2) 0) * (p r ^ 3 / (6 * Φ ^ 2)) := by
          rw [hexp]; ring
      _ ≤ (p r ^ q * logSlope p r * max (X r - 3 / 2) 0) * (centMoment p P₁ P₂ r / p r / r) :=
          mul_le_mul_of_nonneg_left hkey hnn
      _ = p r ^ q * logSlope p r * localRemainder p P₁ P₂ r := by
          simp only [localRemainder, hX]; ring
  -- Integrability of the right-hand side, from `0 ≤ (x - 3/2)₊ v / r ≤ B`.
  have hρnn : ∀ r, 0 < r → 0 ≤ localRemainder p P₁ P₂ r := fun r hr => by
    unfold localRemainder
    exact div_nonneg (mul_nonneg (le_max_right _ _)
      (div_nonneg (hG.centMoment_nonneg r) (hpos r).le)) hr.le
  have hρle : ∀ r, 0 < r → localRemainder p P₁ P₂ r ≤ momSlope p P₁ P₂ r := by
    intro r hr
    simpa [localForm] using local_bound_remainder hG hr 0
  have hbound : Integrable (fun r => p r ^ q * (logSlope p r * momSlope p P₁ P₂ r)) :=
    hS.integrable_rpow_mul hq (hS.polyBd_logSlope.mul hS.polyBd_momSlope)
      (hS.measurable_logSlope.mul hS.measurable_momSlope)
  have hmeas : Measurable (fun r => p r ^ q * logSlope p r * localRemainder p P₁ P₂ r) := by
    have := hS.measurable_p
    have := hS.measurable_P₁
    have := hS.measurable_P₂
    have := hS.measurable_logSlope
    unfold localRemainder centMoment
    fun_prop
  have hRint : IntegrableOn (fun r => p r ^ q * logSlope p r * localRemainder p P₁ P₂ r)
      (Ioi 0) := by
    refine hbound.integrableOn.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
    have hr : 0 < r := hr
    have ha := ha_nn r hr.le
    have hpq := (Real.rpow_pos_of_pos (hpos r) q).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hpq ha) (hρnn r hr)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hρle r hr) ha) hpq
  -- Conclusion.
  have hmono : ∫ r in Ioi 0, P ^ (q + 3) / (6 * Φ ^ 2) * ψ r ≤
      ∫ r in Ioi 0, p r ^ q * logSlope p r * localRemainder p P₁ P₂ r := by
    refine integral_mono_of_nonneg ?_ hRint ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
      exact mul_nonneg (by positivity) (hψnn r hr)
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hpt)
  rw [integral_const_mul, hψint] at hmono
  have e : P ^ (q + 3) * Real.exp (-(3 * (q + 3) / 2)) / (3 * Φ ^ 2 * (q + 3) ^ 2) =
      2 * (P ^ (q + 3) / (6 * Φ ^ 2) * (Real.exp (-((q + 3) * (3 / 2))) / (q + 3) ^ 2)) := by
    rw [show -((q + 3) * (3 / 2)) = -(3 * (q + 3) / 2) by ring]
    field_simp
    ring
  rw [e]
  linarith

end BNT
