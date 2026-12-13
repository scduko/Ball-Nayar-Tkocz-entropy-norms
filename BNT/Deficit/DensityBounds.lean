/-
# One-dimensional bounds used in Lemma 5.2

* (5.9): a nonnegative function bounded by `Λ` with mass `μ` has second moment about any point at
  least `μ³ / (12 Λ²)` (`moment_ge_of_le`).
* An even log-concave function with positive integral is continuous at `0`
  (`IsLogConcave.continuousAt_zero_of_even`).
* An even log-concave probability density `p` has `p(0)² E Z² ≤ 1/2`
  (`sq_mul_moment_le`): `p` crosses the Laplace density `p(0) e^{-2 p(0) |z|}` (same mass, same
  value at `0`) only once on `[0, ∞)`, from above, so its second moment is the smaller one.
* An even integrable log-concave function has a finite second moment (`Det.integrable_sq_mul`).
* `2 r p(r) ≤ 1` for an even log-concave probability density (`two_mul_mul_le_one`).
* `N_q(p) ≥ 1 / sup p` (`inv_le_entropyPow`).
-/
import BNT.LogConcave1D
import BNT.Approximation.LogConcaveAux

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace Dens

/-- `z² e^{-b|z|}` is integrable. -/
lemma integrable_sq_mul_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℝ => z ^ 2 * Real.exp (-b * |z|)) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_abs (half_pos hb)).const_mul (8 / b ^ 2)) ?_ ?_
  · exact (by fun_prop : Continuous fun z : ℝ => z ^ 2 * Real.exp (-b * |z|)).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ b / 2 * |z|)
    have hz : z ^ 2 ≤ 8 / b ^ 2 * Real.exp (b / 2 * |z|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
      nlinarith [abs_nonneg z, Real.exp_pos (b / 2 * |z|)]
    calc z ^ 2 * Real.exp (-b * |z|) ≤ 8 / b ^ 2 * Real.exp (b / 2 * |z|) * Real.exp (-b * |z|) :=
          mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
      _ = 8 / b ^ 2 * Real.exp (-(b / 2) * |z|) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf

lemma integral_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    ∫ z : ℝ, Real.exp (-b * |z|) = 2 / b := by
  rw [integral_comp_abs (f := fun x => Real.exp (-b * x))]
  rw [integral_exp_mul_Ioi (neg_lt_zero.2 hb)]
  simp only [mul_zero, Real.exp_zero]
  field_simp

lemma integral_sq_mul_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    ∫ z : ℝ, z ^ 2 * Real.exp (-b * |z|) = 4 / b ^ 3 := by
  have e : (fun z : ℝ => z ^ 2 * Real.exp (-b * |z|)) =
      fun z => (fun x => x ^ 2 * Real.exp (-b * x)) |z| := by
    funext z; simp only [sq_abs]
  rw [e, integral_comp_abs (f := fun x => x ^ 2 * Real.exp (-b * x))]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := b) (by norm_num) hb
  have e2 : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x) =
      ∫ x in Ioi (0 : ℝ), x ^ ((3 : ℝ) - 1) * Real.exp (-(b * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul]
  rw [e2, h, show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  simp only [Nat.factorial, Nat.cast_ofNat]
  rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num
  field_simp
  norm_num

/-- Single crossing: a log-concave `p` and the Laplace profile `p 0 * exp (-c z)` with the same
value at `0`: once `p` drops below the profile on `[0, ∞)`, it stays (weakly) below. -/
lemma le_laplace_of_lt {p : ℝ → ℝ} (hp : IsLogConcave p) (hP : 0 < p 0) (c : ℝ)
    {z₀ z : ℝ} (hz₀ : 0 ≤ z₀) (hz : z₀ < z)
    (hlt : p z₀ < p 0 * Real.exp (-c * z₀)) : p z ≤ p 0 * Real.exp (-c * z) := by
  by_contra! hgt
  have hz0 : 0 < z := hz₀.trans_lt hz
  rcases hz₀.eq_or_lt with h0 | h0
  · subst h0
    simp at hlt
  set θ := z₀ / z with hθ
  have hθ0 : 0 < θ := div_pos h0 hz0
  have hθ1 : θ ≤ 1 := (div_le_one hz0).2 hz.le
  have h := hp.2 0 z θ hθ0.le hθ1
  have e : (1 - θ) • (0 : ℝ) + θ • z = z₀ := by
    rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add, hθ, div_mul_cancel₀ _ hz0.ne']
  rw [e] at h
  have hℓ : p 0 * Real.exp (-c * z₀) = p 0 ^ (1 - θ) * (p 0 * Real.exp (-c * z)) ^ θ := by
    rw [Real.mul_rpow hP.le (Real.exp_pos _).le, ← Real.exp_mul, ← mul_assoc,
      ← Real.rpow_add hP, sub_add_cancel, Real.rpow_one, hθ]
    congr 2
    field_simp
  have hlt' : p 0 ^ (1 - θ) * (p 0 * Real.exp (-c * z)) ^ θ < p 0 ^ (1 - θ) * p z ^ θ :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) hgt hθ0)
      (Real.rpow_pos_of_pos hP _)
  linarith

end Dens

namespace Det

/-- `z² e^{-c|z|} ≤ (16/c²) e^{-c|z|/2}`. -/
lemma sq_mul_exp_le {c : ℝ} (hc : 0 < c) (z : ℝ) :
    z ^ 2 * Real.exp (-c * |z|) ≤ 16 / c ^ 2 * Real.exp (-(c / 2) * |z|) := by
  have h1 : c * |z| / 4 ≤ Real.exp (c * |z| / 4) := by
    have := Real.add_one_le_exp (c * |z| / 4); linarith
  have h0 : 0 ≤ c * |z| / 4 := by positivity
  have h2 : (c * |z| / 4) ^ 2 ≤ Real.exp (c * |z| / 4) ^ 2 := pow_le_pow_left₀ h0 h1 2
  rw [← Real.exp_nat_mul] at h2
  have e1 : Real.exp (-c * |z|) =
      Real.exp (-(c / 2) * |z|) * Real.exp (-(↑(2 : ℕ) * (c * |z| / 4))) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [e1]
  have h3 : z ^ 2 * Real.exp (-(↑(2 : ℕ) * (c * |z| / 4))) ≤ 16 / c ^ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
    rw [this]
    nlinarith
  have h4 := Real.exp_pos (-(c / 2) * |z|)
  calc z ^ 2 * (Real.exp (-(c / 2) * |z|) * Real.exp (-(↑(2 : ℕ) * (c * |z| / 4))))
      = (z ^ 2 * Real.exp (-(↑(2 : ℕ) * (c * |z| / 4)))) * Real.exp (-(c / 2) * |z|) := by ring
    _ ≤ 16 / c ^ 2 * Real.exp (-(c / 2) * |z|) := mul_le_mul_of_nonneg_right h3 h4.le

/-- An even integrable log-concave function on `ℝ` has a finite second moment. -/
lemma integrable_sq_mul {p : ℝ → ℝ} (hp : IsLogConcave p) (heven : ∀ z, p (-z) = p z)
    (hint : Integrable p) : Integrable fun z => z ^ 2 * p z := by
  obtain ⟨A, c, hc, hA⟩ := hp.exists_exp_bound heven hint
  have hA0 : 0 ≤ A := by
    have := hA 0
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact (hp.nonneg 0).trans this
  refine Integrable.mono' (g := fun z => A * (16 / c ^ 2) * Real.exp (-(c / 2) * |z|)) ?_ ?_ ?_
  · exact (integrable_exp_neg_mul_abs (half_pos hc)).const_mul _
  · exact ((continuous_pow 2).measurable.mul hp.measurable).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg z) (hp.nonneg z))]
    calc z ^ 2 * p z ≤ z ^ 2 * (A * Real.exp (-c * |z|)) :=
          mul_le_mul_of_nonneg_left (hA z) (sq_nonneg z)
      _ = A * (z ^ 2 * Real.exp (-c * |z|)) := by ring
      _ ≤ A * (16 / c ^ 2 * Real.exp (-(c / 2) * |z|)) :=
          mul_le_mul_of_nonneg_left (sq_mul_exp_le hc z) hA0
      _ = A * (16 / c ^ 2) * Real.exp (-(c / 2) * |z|) := by ring

end Det

/-- (5.9) A function `0 ≤ g ≤ Λ` has second moment about `b` at least `(∫ g)³ / (12 Λ²)`. -/
theorem moment_ge_of_le {g : ℝ → ℝ} {Λ : ℝ} (b : ℝ) (hΛ : 0 < Λ) (hg0 : ∀ y, 0 ≤ g y)
    (hgΛ : ∀ y, g y ≤ Λ) (hg : Integrable g) (hg2 : Integrable fun y => (y - b) ^ 2 * g y) :
    (∫ y, g y) ^ 3 / (12 * Λ ^ 2) ≤ ∫ y, (y - b) ^ 2 * g y := by
  set μ := ∫ y, g y with hμ
  have hμ0 : 0 ≤ μ := integral_nonneg hg0
  set s := μ / (2 * Λ) with hs
  have hs0 : 0 ≤ s := div_nonneg hμ0 (by positivity)
  set ψ : ℝ → ℝ := fun y => Λ * ((y - b) ^ 2 - s ^ 2) with hψ
  have hψc : Continuous ψ := by fun_prop
  have hψint : Integrable ((Icc (b - s) (b + s)).indicator ψ) :=
    (hψc.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hle : ∀ y, s ^ 2 * g y + (Icc (b - s) (b + s)).indicator ψ y ≤ (y - b) ^ 2 * g y := by
    intro y
    by_cases hy : y ∈ Icc (b - s) (b + s)
    · rw [indicator_of_mem hy]
      rw [mem_Icc] at hy
      have h1 : (y - b) ^ 2 ≤ s ^ 2 := by nlinarith
      simp only [hψ]
      nlinarith [hgΛ y, hg0 y]
    · rw [indicator_of_notMem hy, add_zero]
      rw [mem_Icc, not_and_or, not_le, not_le] at hy
      have h1 : s ^ 2 ≤ (y - b) ^ 2 := by
        rcases hy with hy | hy <;> nlinarith
      exact mul_le_mul_of_nonneg_right h1 (hg0 y)
  have hI : ∫ y, (Icc (b - s) (b + s)).indicator ψ y = -(4 * Λ * s ^ 3 / 3) := by
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => Λ * ((y - b) ^ 3 / 3 - s ^ 2 * y))]
    · ring
    · intro x _
      have h := (((((hasDerivAt_id' x).sub_const b).pow 3).div_const 3).sub
        ((hasDerivAt_id' x).const_mul (s ^ 2))).const_mul Λ
      convert h using 1
      simp only [hψ]
      push_cast
      ring
    · exact hψc.intervalIntegrable _ _
  calc μ ^ 3 / (12 * Λ ^ 2) = s ^ 2 * μ + -(4 * Λ * s ^ 3 / 3) := by
        rw [hs]; field_simp; ring
    _ = ∫ y, (s ^ 2 * g y + (Icc (b - s) (b + s)).indicator ψ y) := by
        rw [integral_add (hg.const_mul _) hψint, integral_const_mul, hI]
    _ ≤ ∫ y, (y - b) ^ 2 * g y := integral_mono ((hg.const_mul _).add hψint) hg2 hle

/-- An even log-concave function with positive integral is continuous at `0`. -/
theorem IsLogConcave.continuousAt_zero_of_even {p : ℝ → ℝ} (hp : IsLogConcave p)
    (heven : ∀ z, p (-z) = p z) (hpos : 0 < ∫ z, p z) :
    ContinuousAt p 0 := by
  obtain ⟨x₁, hx₁, hpx₁⟩ : ∃ x₁ > 0, 0 < p x₁ := by
    by_contra! h
    have hz : ∀ z, z ≠ 0 → p z = 0 := by
      intro z hz
      rcases hz.lt_or_gt with hz | hz
      · rw [← heven]; exact le_antisymm (h _ (neg_pos.2 hz)) (hp.nonneg _)
      · exact le_antisymm (h _ hz) (hp.nonneg _)
    have hae : p =ᵐ[volume] 0 := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with z hz'
      exact hz z hz'
    rw [integral_congr_ae hae] at hpos
    simp at hpos
  have hmax := hp.le_zero_of_even heven
  have h0 : 0 < p 0 := hpx₁.trans_le (hmax x₁)
  set L : ℝ → ℝ := fun z => p 0 ^ (1 - |z| / x₁) * p x₁ ^ (|z| / x₁) with hL
  have hLc : Continuous L := by
    refine (continuous_const.rpow (by fun_prop) fun _ => Or.inl h0.ne').mul
      (continuous_const.rpow (by fun_prop) fun _ => Or.inl hpx₁.ne')
  have hL0 : L 0 = p 0 := by simp [hL]
  have hLle : ∀ z, |z| ≤ x₁ → L z ≤ p z := by
    intro z hz
    have h := hp.2 0 x₁ (|z| / x₁) (by positivity) ((div_le_one hx₁).2 hz)
    have e : (1 - |z| / x₁) • (0 : ℝ) + (|z| / x₁) • x₁ = |z| := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hx₁.ne']
    rw [e] at h
    have habs : p |z| = p z := by
      rcases abs_choice z with h | h <;> rw [h]
      exact heven z
    rw [← habs]
    exact h
  have hlim : Tendsto L (𝓝 0) (𝓝 (p 0)) := hL0 ▸ hLc.tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall hmax)
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hx₁) hx₁] with z hz
  exact hLle z (abs_le.2 ⟨hz.1.le, hz.2.le⟩)

/-- The variance of an even log-concave probability density is at most `1 / (2 p(0)²)`. -/
theorem sq_mul_moment_le {p : ℝ → ℝ} (hp : IsLogConcave p) (heven : ∀ z, p (-z) = p z)
    (hint : Integrable p) (h1 : ∫ z, p z = 1) :
    p 0 ^ 2 * ∫ z, z ^ 2 * p z ≤ 1 / 2 := by
  rcases (hp.nonneg 0).eq_or_lt with hP | hP
  · rw [← hP]; norm_num
  set P := p 0 with hPdef
  have hint2 : Integrable fun z => z ^ 2 * p z := Det.integrable_sq_mul hp heven hint
  have h2P : 0 < 2 * P := by positivity
  set ℓ : ℝ → ℝ := fun z => P * Real.exp (-(2 * P) * |z|) with hℓ
  have hℓ0 : ∀ z, 0 ≤ ℓ z := fun z => by positivity
  have hℓ_int : Integrable ℓ := (integrable_exp_neg_mul_abs h2P).const_mul P
  have hℓ2_int : Integrable fun z => z ^ 2 * ℓ z := by
    refine ((Dens.integrable_sq_mul_exp_neg_mul_abs h2P).const_mul P).congr
      (ae_of_all _ fun z => ?_)
    simp only [hℓ]; ring
  have hℓ1 : ∫ z, ℓ z = 1 := by
    simp only [hℓ]
    rw [integral_const_mul, Dens.integral_exp_neg_mul_abs h2P]
    field_simp
  have hℓ2 : ∫ z, z ^ 2 * ℓ z = 1 / (2 * P ^ 2) := by
    have : (fun z => z ^ 2 * ℓ z) = fun z => P * (z ^ 2 * Real.exp (-(2 * P) * |z|)) := by
      funext z; simp only [hℓ]; ring
    rw [this, integral_const_mul, Dens.integral_sq_mul_exp_neg_mul_abs h2P]
    field_simp
    ring
  have habs : ∀ z, p |z| = p z := by
    intro z
    rcases abs_choice z with h | h <;> rw [h]
    exact heven z
  have hℓabs : ∀ z, ℓ |z| = ℓ z := by intro z; simp only [hℓ, abs_abs]
  have hℓpos : ∀ z, 0 ≤ z → ℓ z = P * Real.exp (-(2 * P) * z) := by
    intro z hz; simp only [hℓ, abs_of_nonneg hz]
  -- the comparison `∫ z² p ≤ ∫ z² ℓ`
  have hdiff_int : Integrable fun z => p z - ℓ z := hint.sub hℓ_int
  have hdiff : ∫ z, (p z - ℓ z) = 0 := by
    rw [integral_sub hint hℓ_int, h1, hℓ1, sub_self]
  have key : ∫ z, z ^ 2 * p z ≤ ∫ z, z ^ 2 * ℓ z := by
    set S : Set ℝ := {z | 0 ≤ z ∧ p z < ℓ z} with hS
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · -- `ℓ ≤ p` everywhere, hence `p = ℓ` a.e.
      have hge : ∀ z, ℓ z ≤ p z := by
        intro z
        rw [← habs, ← hℓabs]
        by_contra! h
        have : |z| ∈ S := ⟨abs_nonneg z, h⟩
        rw [hSe] at this
        exact this
      have hae : (fun z => p z - ℓ z) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun z => sub_nonneg.2 (hge z)) hdiff_int).1 hdiff
      refine le_of_eq (integral_congr_ae ?_)
      filter_upwards [hae] with z hz
      simp only [Pi.zero_apply, sub_eq_zero] at hz
      rw [hz]
    · set c := sInf S with hc
      have hbdd : BddBelow S := ⟨0, fun z hz => hz.1⟩
      have hc0 : 0 ≤ c := le_csInf hSne fun z hz => hz.1
      have hpt : ∀ z, (z ^ 2 - c ^ 2) * (p z - ℓ z) ≤ 0 := by
        intro z
        rw [← sq_abs z, ← habs, ← hℓabs]
        set a := |z|
        have ha : 0 ≤ a := abs_nonneg z
        rcases lt_trichotomy a c with hac | hac | hac
        · have hnot : a ∉ S := fun h => (csInf_le hbdd h).not_gt hac
          have hge : ℓ a ≤ p a := by
            by_contra! h
            exact hnot ⟨ha, h⟩
          exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (sub_nonneg.2 hge)
        · rw [hac, sub_self, zero_mul]
        · obtain ⟨z₀, hz₀S, hz₀⟩ := exists_lt_of_csInf_lt hSne hac
          have hle : p a ≤ ℓ a := by
            have := Dens.le_laplace_of_lt hp hP (2 * P) hz₀S.1 hz₀
              (by rw [← hℓpos z₀ hz₀S.1]; exact hz₀S.2)
            rwa [← hℓpos a ha] at this
          exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (sub_nonpos.2 hle)
      have hI := integral_nonpos (μ := volume) hpt
      have e : (fun z => (z ^ 2 - c ^ 2) * (p z - ℓ z)) =
          fun z => (z ^ 2 * p z - z ^ 2 * ℓ z) - c ^ 2 * (p z - ℓ z) := by
        funext z; ring
      have hA : Integrable fun z => z ^ 2 * p z - z ^ 2 * ℓ z := hint2.sub hℓ2_int
      have hB : Integrable fun z => c ^ 2 * (p z - ℓ z) := hdiff_int.const_mul _
      rw [e, integral_sub hA hB, integral_const_mul,
        hdiff, integral_sub hint2 hℓ2_int] at hI
      linarith
  calc P ^ 2 * ∫ z, z ^ 2 * p z ≤ P ^ 2 * ∫ z, z ^ 2 * ℓ z := by gcongr
    _ = 1 / 2 := by rw [hℓ2]; field_simp

/-- `2 r p(r) ≤ ∫_{-r}^r p ≤ 1` for an even log-concave probability density. -/
theorem two_mul_mul_le_one {p : ℝ → ℝ} (hp : IsLogConcave p) (heven : ∀ z, p (-z) = p z)
    (hint : Integrable p) (h1 : ∫ z, p z = 1) {r : ℝ} (hr : 0 ≤ r) : 2 * r * p r ≤ 1 := by
  have hanti := Approx.antitoneOn_of_isLogConcave_even hp heven
  have hle : ∀ z ∈ Icc (-r) r, p r ≤ p z := by
    intro z hz
    have habs : p |z| = p z := by
      rcases abs_choice z with h | h <;> rw [h]
      exact heven z
    rw [← habs]
    exact hanti (mem_Ici.2 (abs_nonneg z)) (mem_Ici.2 hr) (abs_le.2 hz)
  have h := setIntegral_ge_of_const_le measurableSet_Icc measure_Icc_lt_top.ne hle
    hint.integrableOn
  rw [Real.volume_real_Icc_of_le (by linarith), smul_eq_mul] at h
  calc 2 * r * p r = (r - -r) * p r := by ring
    _ ≤ ∫ z in Icc (-r) r, p z := h
    _ ≤ ∫ z, p z := setIntegral_le_integral hint (ae_of_all _ hp.nonneg)
    _ = 1 := h1

/-- `N_q(p) ≥ 1/P` for a probability density bounded by `P`. -/
theorem inv_le_entropyPow {p : ℝ → ℝ} {q P : ℝ} (hq : 0 < q) (hP : 0 < P)
    (hp0 : ∀ z, 0 ≤ p z) (hpP : ∀ z, p z ≤ P) (hint : Integrable p) (h1 : ∫ z, p z = 1)
    (hint_q : Integrable fun z => p z ^ q) (hint_log : Integrable fun z => Real.negMulLog (p z)) :
    P⁻¹ ≤ entropyPow q p := by
  unfold entropyPow
  split_ifs with hq1
  · have hb : ∀ z, -Real.log P * p z ≤ Real.negMulLog (p z) := by
      intro z
      rcases (hp0 z).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [Real.negMulLog]
        have := Real.log_le_log h (hpP z)
        nlinarith
    have hI : -Real.log P ≤ ∫ z, Real.negMulLog (p z) :=
      calc -Real.log P = ∫ z, -Real.log P * p z := by rw [integral_const_mul, h1, mul_one]
        _ ≤ _ := integral_mono (hint.const_mul _) hint_log hb
    calc P⁻¹ = Real.exp (-Real.log P) := by rw [Real.exp_neg, Real.exp_log hP]
      _ ≤ _ := Real.exp_le_exp.2 hI
  · have hq1' : (1 - q) ≠ 0 := sub_ne_zero.2 (Ne.symm hq1)
    have hPe : P⁻¹ = (P ^ (q - 1)) ^ (1 - q)⁻¹ := by
      rw [← Real.rpow_mul hP.le]
      have : (q - 1) * (1 - q)⁻¹ = -1 := by field_simp; ring
      rw [this, Real.rpow_neg_one]
    have hsplit : ∀ z, p z ^ q = p z ^ (q - 1) * p z := by
      intro z
      rcases (hp0 z).eq_or_lt with h | h
      · rw [← h, Real.zero_rpow hq.ne', mul_zero]
      · rw [← Real.rpow_add_one h.ne']; ring_nf
    rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · have hb : ∀ z, P ^ (q - 1) * p z ≤ p z ^ q := by
        intro z
        rcases (hp0 z).eq_or_lt with h | h
        · rw [← h, Real.zero_rpow hq.ne']; simp
        · rw [hsplit z]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos h (hpP z) (by linarith)) (hp0 z)
      have hI : P ^ (q - 1) ≤ ∫ z, p z ^ q :=
        calc P ^ (q - 1) = ∫ z, P ^ (q - 1) * p z := by rw [integral_const_mul, h1, mul_one]
          _ ≤ _ := integral_mono (hint.const_mul _) hint_q hb
      rw [hPe]
      exact Real.rpow_le_rpow (by positivity) hI (inv_nonneg.2 (by linarith))
    · have hb : ∀ z, p z ^ q ≤ P ^ (q - 1) * p z := by
        intro z
        rw [hsplit z]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hp0 z) (hpP z) (by linarith)) (hp0 z)
      have hI : ∫ z, p z ^ q ≤ P ^ (q - 1) :=
        calc ∫ z, p z ^ q ≤ ∫ z, P ^ (q - 1) * p z := integral_mono hint_q (hint.const_mul _) hb
          _ = P ^ (q - 1) := by rw [integral_const_mul, h1, mul_one]
      have hpos : 0 < ∫ z, p z ^ q := by
        have hsupp : Function.support (fun z => p z ^ q) = Function.support p := by
          ext z
          simp only [Function.mem_support, ne_eq, Real.rpow_eq_zero_iff_of_nonneg (hp0 z),
            not_and, not_not]
          exact ⟨fun h h' => (h h' |> fun h'' => absurd h'' hq.ne'), fun h h' => absurd h' h⟩
        rw [integral_pos_iff_support_of_nonneg (fun z => Real.rpow_nonneg (hp0 z) q) hint_q,
          hsupp, ← integral_pos_iff_support_of_nonneg hp0 hint, h1]
        exact one_pos
      rw [hPe]
      exact Real.rpow_le_rpow_of_nonpos hpos hI (inv_nonpos.2 (by linarith))

end BNT
