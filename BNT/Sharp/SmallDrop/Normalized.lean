/-
# Lemma 6.2 under the normalization (5.3)

Let `G` be a nice density with `p(0) = G(0,0) = 1`, let `r > 0` with
`x = log (p(0)/p(r)) ≤ 1/2`, and let `b ∈ ℝ`. With `γ = (m(r) - b)/r` and
`Q = Q_r(b) = 2 b² - r S_γ'(r)/p(r)` we have `r (B - 2 b d + L' b²) = Q - L b²` by (4.3), and:

* `x/2 ≤ L ≤ x ≤ 1/2` and the moving interval bound give `Q ≥ (3/2) L b²`, hence
  `Q - L b² ≥ Q/3` and `Q - L b² ≥ (x/4) b²`;
* for `|b| ≤ b₀ = 1/4800`, matched shifts give `Q ≳ M(0) - M(r)`
  (`shear_form_ge_moment_loss`), and Lemma 6.1 gives `M(0) - M(r) ≳ (1 - e^{-x})² ≳ x²`;
* for `|b| > b₀`, `(x/4) b² ≳ x²` since `x ≤ 1/2`.
-/
import BNT.Sharp.SmallDrop.OneSided

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace SmallDrop

variable {G : ℝ × ℝ → ℝ} (hG : IsNiceDensity G)
include hG

/-- The log-slope `a = -p'/p` of the marginal of a nice density is nondecreasing. -/
lemma logSlope_secMoment_zero_monotone : Monotone (logSlope (secMoment G 0)) := by
  have hpos := hG.secMoment_zero_pos
  have hd := hG.differentiable_secMoment' 0
  have hderiv : ∀ x, HasDerivAt (fun x => Real.log (secMoment G 0 x))
      (deriv (secMoment G 0) x / secMoment G 0 x) x :=
    fun x => (hd x).hasDerivAt.log (hpos x).ne'
  have hanti := (concaveOn_log_of_isLogConcave hG.isLogConcave_secMoment_zero hpos).antitoneOn_deriv
    (fun x _ => (hderiv x).differentiableAt)
  intro x y hxy
  have h := hanti (mem_univ x) (mem_univ y) hxy
  rw [(hderiv x).deriv, (hderiv y).deriv] at h
  unfold logSlope
  rw [neg_div, neg_div]
  linarith

/-- The lower bound in (4.1): `x/2 ≤ L`. -/
lemma half_drop_le_avgDrop {r : ℝ} (hr : 0 < r) :
    Real.log (secMoment G 0 0 / secMoment G 0 r) / 2 ≤ avgDrop (logSlope (secMoment G 0)) r :=
  half_drop_le_avgDrop_of hG.secMoment_zero_pos (hG.differentiable_secMoment' 0)
    (hG.continuous_deriv_secMoment' 0) ((logSlope_secMoment_zero_monotone hG).monotoneOn _) hr

/-- `M(0) ≤ 1/2` under the normalization (5.3) (Lemma 5.2). -/
lemma secMoment_two_zero_le (hp0 : secMoment G 0 0 = 1) (hG0 : G 0 = 1) :
    secMoment G 2 0 ≤ 1 / 2 := by
  have hlc : IsLogConcave (fun y => G (0, y)) := hG.logConcave.section_snd 0
  have heven : ∀ y : ℝ, G (0, -y) = G (0, y) := fun y => by
    have := hG.even (0, y)
    simpa only [Prod.neg_mk, neg_zero] using this
  have hint : Integrable (fun y => G (0, y)) := by simpa using hG.integrable_pow_mul 0 0
  have h1 : ∫ y, G (0, y) = 1 := by simpa [secMoment] using hp0
  have h := sq_mul_moment_le hlc heven hint h1
  have h00 : G ((0 : ℝ), (0 : ℝ)) = 1 := hG0
  simp only [h00, one_pow, one_mul] at h
  exact h

/-- `p(r) ≥ 1/2` when `p(0) = 1` and the logarithmic drop is at most `1/2`. -/
lemma half_le_secMoment_of_drop (hp0 : secMoment G 0 0 = 1) {r : ℝ}
    (hx : Real.log (secMoment G 0 0 / secMoment G 0 r) ≤ 1 / 2) : 1 / 2 ≤ secMoment G 0 r := by
  have hp := hG.secMoment_zero_pos r
  rw [hp0, one_div, Real.log_inv] at hx
  have h := Real.add_one_le_exp (Real.log (secMoment G 0 r))
  rw [Real.exp_log hp] at h
  linarith

/-- **Small shifts** (proof of Lemma 6.2). Under the normalization (5.3), if `p(r) ≥ 1/2` and
`b = m(r) - γ r` satisfies `|b| ≤ 1/4800`, then `Q_r(b) ≳ M(0) - M(r)`. -/
lemma shear_form_ge_moment_loss (hp0 : secMoment G 0 0 = 1) (hG0 : G 0 = 1) {r : ℝ}
    (hpr : 1 / 2 ≤ secMoment G 0 r) (γ : ℝ)
    (hb : |condMean (secMoment G 0) (secMoment G 1) r - γ * r| ≤ 1 / 4800) :
    centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) 0 -
        centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) r ≤
      203184 * (2 * (condMean (secMoment G 0) (secMoment G 1) r - γ * r) ^ 2 -
        r * deriv (shearMoment G γ) r / secMoment G 0 r) := by
  have hp := hG.secMoment_zero_pos r
  have hp1 : secMoment G 0 r ≤ 1 := by
    rw [← hp0]; exact hG.isLogConcave_secMoment_zero.le_zero_of_even hG.secMoment_zero_even r
  have hG1 : ∀ x, G x ≤ 1 := fun x => hG0 ▸ Integ.le_apply_zero hG x
  have hM0le := secMoment_two_zero_le hG hp0 hG0
  have hM0 : centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) 0 = secMoment G 2 0 := by
    simp [centMoment, secMoment_one_zero hG.even]
  have hMM := central_section hG.logConcave hG.even hG.integrable_moment r
  have hMlow := Integ.cube_div_le_centMoment hG r
  rw [hG0] at hMlow
  rw [hM0] at hMM ⊢
  have hS := oneSq_add hG (γ * r) r
  have hE := oneLin_sub hG (γ * r) r
  have hEadd := oneLin_add_ge hG hG1 (γ * r) r
  have hCp := oneLin_sq_le hG 1 (γ * r) r
  have hCm := oneLin_sq_le hG (-1) (γ * r) r
  have hHp0 := oneSq_pos hG 1 (γ * r) r one_ne_zero
  have hHm0 := oneSq_pos hG (-1) (γ * r) r (by norm_num)
  have hKadd := fun t => oneSq_central_add hG t
  have hmi := fun t => matched_ineq hG γ r t
  have hex := fun T => exists_matched hG hp0 hHp0.le hHm0.le (T := T)
  simp only [hp0, mul_one] at hKadd
  obtain ⟨b, hbdef⟩ : ∃ b, b = condMean (secMoment G 0) (secMoment G 1) r - γ * r := ⟨_, rfl⟩
  rw [← hbdef] at hb ⊢
  unfold condMean at hbdef
  unfold centMoment at hMM hMlow ⊢
  generalize oneSq G 1 (γ * r) r = Hp at *
  generalize oneSq G (-1) (γ * r) r = Hm at *
  generalize oneLin G 1 (γ * r) r = Ep at *
  generalize oneLin G (-1) (γ * r) r = Em at *
  generalize secMoment G 2 0 = M₀ at *
  generalize secMoment G 0 r = p at *
  generalize secMoment G 1 r = P₁ at *
  generalize secMoment G 2 r = P₂ at *
  generalize deriv (shearMoment G γ) r = S' at *
  -- the centered moment `M = M(r)` and the identities `S = M + p b²`, `E₊ - E₋ = 2 p b`
  obtain ⟨M, hMdef⟩ : ∃ M, M = P₂ - P₁ ^ 2 / p := ⟨_, rfl⟩
  rw [← hMdef] at hMM hMlow ⊢
  have hS' : Hp + Hm = M + p * b ^ 2 := by
    rw [hS, hMdef, hbdef]; field_simp; ring
  have hE' : Ep - Em = 2 * p * b := by
    rw [hE, hbdef]; field_simp
  have hpb : P₁ - γ * r * p = p * b := by
    rw [hbdef]; field_simp
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  have hbsq : b ^ 2 ≤ (1 / 4800) ^ 2 := by
    rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hpp : p / 2 ≤ p ^ 2 := by
    have := mul_le_mul_of_nonneg_left hpr hp.le
    linarith
  have hp3 : p / 4 ≤ p ^ 3 := by
    have := mul_le_mul_of_nonneg_left hpp hp.le
    linarith
  have hMlow' : p ^ 3 / 12 ≤ M := by
    have : p ^ 3 / (12 * 1 ^ 2) = p ^ 3 / 12 := by norm_num
    rw [this] at hMlow
    exact hMlow
  have hMpos : 1 / 96 ≤ M := by linarith
  -- one-sided first moments are bounded below: `η_± ≥ 1/64`
  have hEp : p / 32 ≤ Ep := by linarith [mul_le_mul_of_nonneg_left hb1 hp.le]
  have hEm : p / 32 ≤ Em := by linarith [mul_le_mul_of_nonneg_left hb2 hp.le]
  -- hence the one-sided second moments are bounded below
  have hHp : 1 / 8192 ≤ Hp := by
    have h1 : (p / 32) ^ 2 ≤ Ep ^ 2 := pow_le_pow_left₀ (by positivity) hEp 2
    have h2 : p * (p / 4096) ≤ p * Hp := by linarith
    have h3 := le_of_mul_le_mul_left h2 hp
    linarith
  have hHm : 1 / 8192 ≤ Hm := by
    have h1 : (p / 32) ^ 2 ≤ Em ^ 2 := pow_le_pow_left₀ (by positivity) hEm 2
    have h2 : p * (p / 4096) ≤ p * Hm := by linarith
    have h3 := le_of_mul_le_mul_left h2 hp
    linarith
  -- and above
  have hpb2 : p * b ^ 2 ≤ 1 * (1 / 4800) ^ 2 := mul_le_mul hp1 hbsq (sq_nonneg b) zero_le_one
  have hpb0 : 0 ≤ p * b ^ 2 := mul_nonneg hp.le (sq_nonneg b)
  have hSle : M + p * b ^ 2 ≤ 1 / 2 + (1 / 4800) ^ 2 := by linarith
  have hM₀0 : 0 ≤ M₀ := by linarith
  -- a matching shift `t` with `|t| ≤ 46`
  obtain ⟨t, ht, hmatch⟩ := hex 46 (by norm_num)
    (by linarith [mul_le_mul_of_nonneg_right hM0le hHp0.le])
    (by linarith [mul_le_mul_of_nonneg_right hM0le hHm0.le])
  have hmt := hmi t hmatch
  rw [hKadd t, hS', hpb] at hmt
  have htsq : t ^ 2 ≤ 46 ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hbt : b * t ≤ 1 / 4800 * 46 := by
    calc b * t ≤ |b * t| := le_abs_self _
      _ = |b| * |t| := abs_mul b t
      _ ≤ 1 / 4800 * 46 := mul_le_mul hb ht (abs_nonneg t) (by norm_num)
  have hv : p * (b ^ 2 + 2 * b * t) ≤ M := by
    have h1 : b ^ 2 + 2 * b * t ≤ 1 / 48 := by linarith
    have h2 : p * (b ^ 2 + 2 * b * t) ≤ p * (1 / 48) := mul_le_mul_of_nonneg_left h1 hp.le
    linarith
  have halg := matched_algebra hp hp1 (by linarith : (0 : ℝ) < M) hMM hv
  -- `p Q ≥ S (M₀ - M)/(M₀ + t²) ≥ (M₀ - M)/203184`
  have hd : 0 ≤ M₀ - M := by linarith
  have hpQ : (M₀ - M) / 203184 ≤ 2 * p * b ^ 2 - r * S' := by
    have h1 : (M₀ - M) / 203184 ≤ (M + p * b ^ 2) * (M₀ - M) / (M₀ + t ^ 2) := by
      have hden : 0 < M₀ + t ^ 2 := add_pos_of_pos_of_nonneg (by linarith) (sq_nonneg t)
      rw [div_le_div_iff₀ (by norm_num) hden]
      have h3 : M₀ + t ^ 2 ≤ (M + p * b ^ 2) * 203184 := by linarith
      linarith [mul_le_mul_of_nonneg_left h3 hd]
    linarith
  have hnn : 0 ≤ 2 * p * b ^ 2 - r * S' := by
    have : 0 ≤ (M₀ - M) / 203184 := div_nonneg hd (by norm_num)
    linarith
  have hQ : 2 * p * b ^ 2 - r * S' ≤ 2 * b ^ 2 - r * S' / p := by
    have e : 2 * b ^ 2 - r * S' / p = (2 * p * b ^ 2 - r * S') / p := by field_simp
    rw [e, le_div_iff₀ hp]
    have := mul_le_mul_of_nonneg_left hp1 hnn
    linarith
  linarith

/-- **Lemma 6.2** under the normalization (5.3) `p(0) = G(0,0) = 1`, assuming the conclusion
`M(0) - M(r) ≥ c₀ (1 - p(r))²` of Lemma 6.1 at `r`. -/
theorem small_drop_normalized {c₀ : ℝ} (hp0 : secMoment G 0 0 = 1) (hG0 : G 0 = 1)
    {r : ℝ} (hr : 0 < r) (hx : Real.log (secMoment G 0 0 / secMoment G 0 r) ≤ 1 / 2)
    (hloss : c₀ * (1 - secMoment G 0 r) ^ 2 ≤
      centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) 0 -
        centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) r) (b : ℝ) :
    min (c₀ / 1083648) (1 / 46080000) * Real.log (secMoment G 0 0 / secMoment G 0 r) ^ 2 ≤
      r * localForm (secMoment G 0) (secMoment G 1) (secMoment G 2) r b := by
  have hpr := half_le_secMoment_of_drop hG hp0 hx
  have hpx : secMoment G 0 r = Real.exp (-Real.log (secMoment G 0 0 / secMoment G 0 r)) := by
    rw [hp0, one_div, Real.log_inv, neg_neg, Real.exp_log (hG.secMoment_zero_pos r)]
  set p := secMoment G 0
  set P₁ := secMoment G 1
  set P₂ := secMoment G 2
  set γ := (condMean p P₁ r - b) / r with hγ
  have hb : condMean p P₁ r - γ * r = b := by rw [hγ]; field_simp; ring
  have hp : 0 < p r := hG.secMoment_zero_pos r
  set L := avgDrop (logSlope p) r
  set x := Real.log (p 0 / p r)
  set Q := 2 * b ^ 2 - r * deriv (shearMoment G γ) r / p r with hQ
  have hμ := hG.amgm_drop hr
  set μ := ∫ s in (0 : ℝ)..r, p s
  have hμpos : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  -- moving interval: Q ≥ 2 (1 - e^{-L}) b²
  have h1 : 2 * (1 - Real.exp (-L)) * b ^ 2 ≤ Q := by
    have hmi := hG.moving_interval hr γ
    rw [hb] at hmi
    have hmi' : deriv (shearMoment G γ) r * μ ≤ 2 * p r ^ 2 * b ^ 2 := (le_div_iff₀ hμpos).mp hmi
    have hrS : r * deriv (shearMoment G γ) r / p r ≤ 2 * r * p r * b ^ 2 / μ := by
      rw [div_le_div_iff₀ hp hμpos]
      have := mul_le_mul_of_nonneg_left hmi' hr.le
      nlinarith
    have hexp : r * p r / μ ≤ Real.exp (-L) := by
      rw [div_le_iff₀ hμpos, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
      exact hμ
    have : 2 * r * p r * b ^ 2 / μ = 2 * b ^ 2 * (r * p r / μ) := by ring
    rw [this] at hrS
    nlinarith [sq_nonneg b]
  have hL := hG.avgDrop_le_drop hr
  have hxL := half_drop_le_avgDrop hG hr
  have hx0 : 0 ≤ x := hL.1.trans hL.2
  have hL12 : L ≤ 1 / 2 := hL.2.trans hx
  have h32 : 3 / 2 * L * b ^ 2 ≤ Q := by
    have := three_quarters_le_one_sub_exp_neg hL.1 hL12
    nlinarith [sq_nonneg b]
  have hsq := hG.shear_quadratic hr b
  rw [← hQ] at hsq
  have hform : r * localForm p P₁ P₂ r b = Q - L * b ^ 2 := by
    rw [hsq]
    unfold localForm
    field_simp
    ring
  rw [hform]
  have hLb : 0 ≤ L * b ^ 2 := mul_nonneg hL.1 (sq_nonneg b)
  rcases le_or_gt |b| (1 / 4800) with hbs | hbl
  · -- small shifts: matched shifts and the loss of second moment
    have hsm := shear_form_ge_moment_loss hG hp0 hG0 hpr γ (by rw [hb]; exact hbs)
    rw [hb] at hsm
    have h34 := three_quarters_le_one_sub_exp_neg hx0 hx
    have h916 : (3 / 4 * x) ^ 2 ≤ (1 - p r) ^ 2 := by
      rw [hpx]; exact pow_le_pow_left₀ (by positivity) h34 2
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    calc min (c₀ / 1083648) (1 / 46080000) * x ^ 2 ≤ c₀ / 1083648 * x ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hx2
      _ ≤ Q / 3 := by
          rcases le_or_gt c₀ 0 with hc | hc
          · have : c₀ / 1083648 * x ^ 2 ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hc (by norm_num)) hx2
            have : 0 ≤ Q := by nlinarith
            linarith
          · have := mul_le_mul_of_nonneg_left h916 hc.le
            nlinarith
      _ ≤ Q - L * b ^ 2 := by linarith
  · -- large shifts: the moving interval bound suffices
    have hb2 : (1 / 4800) ^ 2 ≤ b ^ 2 := by
      rw [← sq_abs b]; exact pow_le_pow_left₀ (by norm_num) hbl.le 2
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    calc min (c₀ / 1083648) (1 / 46080000) * x ^ 2 ≤ 1 / 46080000 * x ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hx2
      _ ≤ x / 4 * (1 / 4800) ^ 2 := by nlinarith
      _ ≤ L / 2 * b ^ 2 := by
          have h1 : x / 4 ≤ L / 2 := by linarith
          have h2 : 0 ≤ x / 4 := by linarith
          calc x / 4 * (1 / 4800) ^ 2 ≤ x / 4 * b ^ 2 := mul_le_mul_of_nonneg_left hb2 h2
            _ ≤ L / 2 * b ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg b)
      _ ≤ Q - L * b ^ 2 := by linarith

end SmallDrop

end BNT
