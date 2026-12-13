/-
# Lemma 4.2: the central section has the largest centered second moment

For an even log-concave planar function `G` with finite second moments on vertical lines, the
unnormalized centered second moment `M_G(z) = min_s ∫ (y+s)² G(z,y) dy` of the section at `z`
is maximal at `z = 0`.

Proof (paper): the one-sided moments `H₊(z,t) = ∫ (y+t)₊² G(z,y) dy` are log-concave in `(z,t)`
by Prékopa's theorem, and `H₋(z,t) = H₊(-z,t)` by symmetry. Choosing `s` with
`H₊(z,s) = H₊(-z,-s)` gives `M_G(z) ≤ 2 √(H₊(z,s) H₊(-z,-s)) ≤ 2 H₊(0,0) = M_G(0)`.
-/
import BNT.Sections
import BNT.Prekopa

open MeasureTheory Real Set Filter
open scoped Topology

namespace BNT

section LogConcaveAux

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The product of two log-concave functions is log-concave. -/
lemma IsLogConcave.mul {f g : E → ℝ} (hf : IsLogConcave f) (hg : IsLogConcave g) :
    IsLogConcave (fun x => f x * g x) := by
  refine ⟨fun x => mul_nonneg (hf.1 x) (hg.1 x), fun x y θ h0 h1 => ?_⟩
  rw [Real.mul_rpow (hf.1 x) (hg.1 x), Real.mul_rpow (hf.1 y) (hg.1 y)]
  calc f x ^ (1 - θ) * g x ^ (1 - θ) * (f y ^ θ * g y ^ θ)
      = (f x ^ (1 - θ) * f y ^ θ) * (g x ^ (1 - θ) * g y ^ θ) := by ring
    _ ≤ f ((1 - θ) • x + θ • y) * g ((1 - θ) • x + θ • y) :=
      mul_le_mul (hf.2 x y θ h0 h1) (hg.2 x y θ h0 h1)
        (mul_nonneg (Real.rpow_nonneg (hg.1 x) _) (Real.rpow_nonneg (hg.1 y) _)) (hf.1 _)

end LogConcaveAux

/-- The positive part `u ↦ max u 0` is log-concave on `ℝ`. -/
lemma isLogConcave_max_zero : IsLogConcave (fun u : ℝ => max u 0) := by
  refine ⟨fun u => le_max_right _ _, fun a b θ h0 h1 => ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · simp
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · simp
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_right ha, Real.zero_rpow (by linarith), zero_mul]
    exact le_max_right _ _
  rcases le_or_gt b 0 with hb | hb
  · rw [max_eq_right hb, Real.zero_rpow (by linarith), mul_zero]
    exact le_max_right _ _
  rw [max_eq_left ha.le, max_eq_left hb.le]
  exact (Real.geom_mean_le_arith_mean2_weighted (by linarith) h0 ha.le hb.le (by ring)).trans
    (le_max_left _ _)

/-- The squared positive part `u ↦ (max u 0)²` is log-concave on `ℝ`. -/
lemma isLogConcave_max_zero_sq : IsLogConcave (fun u : ℝ => (max u 0) ^ 2) := by
  have h : (fun u : ℝ => (max u 0) ^ 2) = fun u => max u 0 * max u 0 := by
    funext u; ring
  rw [h]
  exact isLogConcave_max_zero.mul isLogConcave_max_zero

/-- The integrand `((z,t),y) ↦ (y+t)₊² G(z,y)` of the one-sided moments is log-concave. -/
lemma isLogConcave_shiftIntegrand {G : ℝ × ℝ → ℝ} (hlc : IsLogConcave G) :
    IsLogConcave (fun w : (ℝ × ℝ) × ℝ => (max (w.2 + w.1.2) 0) ^ 2 * G (w.1.1, w.2)) := by
  refine IsLogConcave.mul (f := fun w : (ℝ × ℝ) × ℝ => (max (w.2 + w.1.2) 0) ^ 2)
    (g := fun w : (ℝ × ℝ) × ℝ => G (w.1.1, w.2)) ?_ ?_
  · refine ⟨fun w => sq_nonneg _, fun a b θ h0 h1 => ?_⟩
    have := isLogConcave_max_zero_sq.2 (a.2 + a.1.2) (b.2 + b.1.2) θ h0 h1
    have e : ((1 - θ) • a + θ • b).2 + ((1 - θ) • a + θ • b).1.2 =
        (1 - θ) • (a.2 + a.1.2) + θ • (b.2 + b.1.2) := by
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; ring
    beta_reduce at this ⊢
    rw [e]
    exact this
  · refine ⟨fun w => hlc.nonneg _, fun a b θ h0 h1 => ?_⟩
    have := hlc.2 (a.1.1, a.2) (b.1.1, b.2) θ h0 h1
    convert this using 2

/-- `(max u 0)² ≤ u²`. -/
lemma max_zero_sq_le (u : ℝ) : (max u 0) ^ 2 ≤ u ^ 2 := by
  rcases le_total u 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg u]
  · rw [max_eq_left h]

/-- `u² = (u₊)² + (u₋)²`. -/
lemma sq_eq_max_sq_add (u : ℝ) : u ^ 2 = (max u 0) ^ 2 + (max (-u) 0) ^ 2 := by
  rcases le_total u 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma shift_sq_le (y t : ℝ) : (y + t) ^ 2 ≤ (2 + 2 * t ^ 2) * (1 + y ^ 2) := by
  nlinarith [sq_nonneg (y - t), mul_nonneg (sq_nonneg t) (sq_nonneg y)]

section Sections

variable {G : ℝ × ℝ → ℝ} (hlc : IsLogConcave G)
  (hint : ∀ z, Integrable (fun y => (1 + y ^ 2) * G (z, y)))
include hlc hint

/-- Integrability of `q(y) G(z,y)` for `q` continuous with at most quadratic growth. -/
lemma integrable_mul_sec (z : ℝ) {q : ℝ → ℝ} (hq : Continuous q) (C : ℝ)
    (hC : ∀ y, |q y| ≤ C * (1 + y ^ 2)) : Integrable (fun y => q y * G (z, y)) := by
  refine ((hint z).const_mul C).mono'
    (hq.aestronglyMeasurable.mul (hlc.section_snd z).measurable.aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlc.nonneg _)]
  calc |q y| * G (z, y) ≤ C * (1 + y ^ 2) * G (z, y) :=
        mul_le_mul_of_nonneg_right (hC y) (hlc.nonneg _)
    _ = C * ((1 + y ^ 2) * G (z, y)) := by ring

lemma integrable_shift (z t : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (hφb : ∀ u, |φ u| ≤ u ^ 2) :
    Integrable (fun y => φ (y + t) * G (z, y)) :=
  integrable_mul_sec hlc hint z (q := fun y => φ (y + t)) (by fun_prop) (2 + 2 * t ^ 2)
    fun y => (hφb _).trans (shift_sq_le y t)

lemma integrable_pow_sec (z : ℝ) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun y => y ^ k * G (z, y)) := by
  refine integrable_mul_sec hlc hint z (q := fun y => y ^ k) (by fun_prop) 1 fun y => ?_
  interval_cases k
  · simp; positivity
  · simp only [pow_one, one_mul]
    nlinarith [abs_nonneg y, sq_abs y, sq_nonneg (|y| - 1)]
  · rw [abs_of_nonneg (sq_nonneg _)]; linarith

/-- Continuity of `t ↦ ∫ φ(y+t) G(z,y) dy` by dominated convergence. -/
lemma continuous_integral_shift (z : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφb : ∀ u, |φ u| ≤ u ^ 2) : Continuous (fun t => ∫ y, φ (y + t) * G (z, y)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hGm := (hlc.section_snd z).measurable.aestronglyMeasurable (μ := volume)
  refine continuousAt_of_dominated
    (bound := fun y => (2 + 2 * (|t₀| + 1) ^ 2) * ((1 + y ^ 2) * G (z, y)))
    (Eventually.of_forall fun t =>
      ((by fun_prop : Continuous fun y => φ (y + t)).aestronglyMeasurable.mul hGm))
    ?_ ((hint z).const_mul _)
    (ae_of_all _ fun y => (by fun_prop : Continuous fun t => φ (y + t) * G (z, y)).continuousAt)
  filter_upwards [Ioo_mem_nhds (show t₀ - 1 < t₀ by linarith) (show t₀ < t₀ + 1 by linarith)]
    with t ht
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlc.nonneg _)]
  have h1 : |t| ≤ |t₀| + 1 := by
    have := abs_sub_abs_le_abs_sub t t₀
    have : |t - t₀| < 1 := by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    linarith
  have h2 : t ^ 2 ≤ (|t₀| + 1) ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 : |φ (y + t)| ≤ (2 + 2 * (|t₀| + 1) ^ 2) * (1 + y ^ 2) := by
    refine (hφb _).trans ?_
    nlinarith [sq_nonneg (y - t), mul_nonneg (sq_nonneg (|t₀| + 1)) (sq_nonneg y)]
  calc |φ (y + t)| * G (z, y) ≤ (2 + 2 * (|t₀| + 1) ^ 2) * (1 + y ^ 2) * G (z, y) :=
        mul_le_mul_of_nonneg_right h3 (hlc.nonneg _)
    _ = _ := by ring

end Sections

/-- Reflection `y ↦ -y` for an even `G`: `∫ ((y+t)₋)² G(z,y) dy = ∫ (y-t)₊² G(-z,y) dy`. -/
lemma reflect_shift {G : ℝ × ℝ → ℝ} (heven : ∀ x, G (-x) = G x) (z t : ℝ) :
    ∫ y, (max (-(y + t)) 0) ^ 2 * G (z, y) = ∫ y, (max (y + -t) 0) ^ 2 * G (-z, y) := by
  have h := integral_neg_eq_self (fun y => (max (y + -t) 0) ^ 2 * G (-z, y)) volume
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have := heven (z, y)
  simp only [Prod.neg_mk] at this
  simp only [this, neg_add]

/-- For an even `G`, the first moment of the central section vanishes. -/
lemma secMoment_one_zero {G : ℝ × ℝ → ℝ} (heven : ∀ x, G (-x) = G x) :
    secMoment G 1 0 = 0 := by
  have h := integral_neg_eq_self (fun y : ℝ => y ^ 1 * G (0, y)) volume
  have h2 : ∫ x : ℝ, (-x) ^ 1 * G (0, -x) = -∫ x : ℝ, x ^ 1 * G (0, x) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have := heven (0, y)
    simp only [Prod.neg_mk, neg_zero] at this
    simp only [this]; ring
  unfold secMoment
  linarith

/-- **Lemma 4.2.** -/
theorem central_section {G : ℝ × ℝ → ℝ} (hlc : IsLogConcave G) (heven : ∀ x, G (-x) = G x)
    (hint : ∀ z, Integrable (fun y => (1 + y ^ 2) * G (z, y))) (z : ℝ) :
    centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) z ≤
      centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) 0 := by
  have hGnn : ∀ x, 0 ≤ G x := hlc.nonneg
  have hP10 : secMoment G 1 0 = 0 := secMoment_one_zero heven
  have hc0 : centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) 0 = secMoment G 2 0 := by
    simp [centMoment, hP10]
  rw [hc0]
  have hm : ∀ w (k : ℕ), k ≤ 2 → Integrable (fun y => y ^ k * G (w, y)) :=
    fun w k hk => integrable_pow_sec hlc hint w k hk
  have hP2nn : ∀ w, 0 ≤ secMoment G 2 w := fun w => by
    unfold secMoment
    exact integral_nonneg fun y => mul_nonneg (sq_nonneg y) (hGnn _)
  have hp_nn : 0 ≤ secMoment G 0 z := by
    unfold secMoment
    exact integral_nonneg fun y => mul_nonneg (by positivity) (hGnn _)
  rcases hp_nn.eq_or_lt with hp0 | hp
  · -- degenerate section: `G (z, ·) = 0` a.e.
    have hae : (fun y => G (z, y)) =ᵐ[volume] 0 := by
      have hint0 : Integrable (fun y => G (z, y)) := by simpa using hm z 0 (by norm_num)
      refine (integral_eq_zero_iff_of_nonneg (fun y => hGnn (z, y)) hint0).1 ?_
      simpa [secMoment] using hp0.symm
    have hP2 : secMoment G 2 z = 0 := by
      unfold secMoment
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with y hy
      simp only [Pi.zero_apply] at hy
      simp [hy]
    have : centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) z = 0 := by
      simp [centMoment, hP2, ← hp0]
    rw [this]
    exact hP2nn 0
  -- the one-sided moments `H (z, t) = ∫ (y+t)₊² G(z,y) dy`
  obtain ⟨H, hH⟩ : ∃ H : ℝ × ℝ → ℝ,
      H = fun x => ∫ y, (max (y + x.2) 0) ^ 2 * G (x.1, y) := ⟨_, rfl⟩
  have hφ₁ : Continuous fun u : ℝ => (max u 0) ^ 2 := by fun_prop
  have hφ₁b : ∀ u : ℝ, |(max u 0) ^ 2| ≤ u ^ 2 := fun u => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact max_zero_sq_le u
  have hφ₂ : Continuous fun u : ℝ => (max (-u) 0) ^ 2 := by fun_prop
  have hφ₂b : ∀ u : ℝ, |(max (-u) 0) ^ 2| ≤ u ^ 2 := fun u => by
    rw [abs_of_nonneg (sq_nonneg _)]; simpa using max_zero_sq_le (-u)
  have hHlc : IsLogConcave H := by
    have hi : ∀ x : ℝ × ℝ, Integrable (fun y => (max (y + x.2) 0) ^ 2 * G (x.1, y)) :=
      fun x => integrable_shift (φ := fun u => (max u 0) ^ 2) hlc hint x.1 x.2 hφ₁ hφ₁b
    have h := IsLogConcave.integral_snd
      (f := fun w : (ℝ × ℝ) × ℝ => (max (w.2 + w.1.2) 0) ^ 2 * G (w.1.1, w.2))
      (isLogConcave_shiftIntegrand hlc) (fun x => hi x)
    rw [hH]
    exact h
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ, K = fun t => ∫ y, (max (y + t) 0) ^ 2 * G (z, y) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℝ, L = fun t => ∫ y, (max (-(y + t)) 0) ^ 2 * G (z, y) :=
    ⟨_, rfl⟩
  have hKint : ∀ t, Integrable (fun y => (max (y + t) 0) ^ 2 * G (z, y)) := fun t =>
    integrable_shift (φ := fun u => (max u 0) ^ 2) hlc hint z t hφ₁ hφ₁b
  have hLint : ∀ t, Integrable (fun y => (max (-(y + t)) 0) ^ 2 * G (z, y)) := fun t =>
    integrable_shift (φ := fun u => (max (-u) 0) ^ 2) hlc hint z t hφ₂ hφ₂b
  have hKc : Continuous K := by
    rw [hK]; exact continuous_integral_shift (φ := fun u => (max u 0) ^ 2) hlc hint z hφ₁ hφ₁b
  have hLc : Continuous L := by
    rw [hL]
    exact continuous_integral_shift (φ := fun u => (max (-u) 0) ^ 2) hlc hint z hφ₂ hφ₂b
  -- `K s + L s = ∫ (y+s)² G(z,y) dy`
  have hQ : ∀ s, K s + L s =
      secMoment G 2 z + 2 * s * secMoment G 1 z + s ^ 2 * secMoment G 0 z := by
    intro s
    simp only [hK, hL]
    rw [← integral_add (hKint s) (hLint s)]
    have e : (fun y => (max (y + s) 0) ^ 2 * G (z, y) + (max (-(y + s)) 0) ^ 2 * G (z, y)) =
        fun y => (y ^ 2 * G (z, y) + (2 * s) * (y ^ 1 * G (z, y))) +
          s ^ 2 * (y ^ 0 * G (z, y)) := by
      funext y; rw [← add_mul, ← sq_eq_max_sq_add]; ring
    have i12 : Integrable (fun y => y ^ 2 * G (z, y) + 2 * s * (y ^ 1 * G (z, y))) :=
      (hm z 2 (by norm_num)).add ((hm z 1 (by norm_num)).const_mul _)
    rw [e, integral_add i12 ((hm z 0 (by norm_num)).const_mul _), integral_add
      (hm z 2 (by norm_num)) ((hm z 1 (by norm_num)).const_mul _), integral_const_mul,
      integral_const_mul]
    rfl
  have hL_le : ∀ s, 0 ≤ s → L s ≤ secMoment G 2 z := by
    intro s hs
    simp only [hL]
    unfold secMoment
    refine integral_mono (hLint s) (hm z 2 (by norm_num))
      fun y => mul_le_mul_of_nonneg_right ?_ (hGnn _)
    rcases le_total (-(y + s)) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg y]
    · rw [max_eq_left h]; nlinarith [mul_nonneg hs h, mul_nonneg hs hs]
  have hK_le : ∀ s, s ≤ 0 → K s ≤ secMoment G 2 z := by
    intro s hs
    simp only [hK]
    unfold secMoment
    refine integral_mono (hKint s) (hm z 2 (by norm_num))
      fun y => mul_le_mul_of_nonneg_right ?_ (hGnn _)
    rcases le_total (y + s) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg y]
    · rw [max_eq_left h]; nlinarith [mul_nonneg (neg_nonneg.2 hs) h, sq_nonneg s]
  -- intermediate value theorem: find `s` with `K s = L s`
  obtain ⟨b, hb⟩ : ∃ b, b = secMoment G 2 z + (2 * |secMoment G 1 z| + 1) / secMoment G 0 z :=
    ⟨_, rfl⟩
  have hfrac : 0 < (2 * |secMoment G 1 z| + 1) / secMoment G 0 z := by positivity
  have hfrac' : (2 * |secMoment G 1 z| + 1) / secMoment G 0 z * secMoment G 0 z =
      2 * |secMoment G 1 z| + 1 := div_mul_cancel₀ _ hp.ne'
  have hb0 : 0 ≤ b := by rw [hb]; linarith [hP2nn z]
  have hbP2 : secMoment G 2 z ≤ b := by rw [hb]; linarith
  have hbp : 2 * |secMoment G 1 z| + 1 ≤ b * secMoment G 0 z := by
    rw [hb, add_mul, hfrac']; nlinarith [mul_nonneg (hP2nn z) hp.le]
  have hbb := mul_le_mul_of_nonneg_left hbp hb0
  have hP1a : 0 ≤ b * (secMoment G 1 z + |secMoment G 1 z|) :=
    mul_nonneg hb0 (by linarith [neg_abs_le (secMoment G 1 z)])
  have hP1b : 0 ≤ b * (|secMoment G 1 z| - secMoment G 1 z) :=
    mul_nonneg hb0 (by linarith [le_abs_self (secMoment G 1 z)])
  have hDb : 0 ≤ K b - L b := by
    have := hQ b; have := hL_le b hb0; nlinarith
  have hDnb : K (-b) - L (-b) ≤ 0 := by
    have := hQ (-b); have := hK_le (-b) (by linarith); nlinarith
  obtain ⟨s, -, hs⟩ :=
    intermediate_value_Icc (by linarith : -b ≤ b) (hKc.sub hLc).continuousOn ⟨hDnb, hDb⟩
  have hKs : K s = L s := by
    have hs' : K s - L s = 0 := hs
    linarith
  -- log-concavity of `H` at the midpoint of `(z, s)` and `(-z, -s)`
  have hHK : H (z, s) = K s := by simp only [hH, hK]
  have hHL : H (-z, -s) = L s := by
    simp only [hH, hL]; exact (reflect_shift heven z s).symm
  have hKnn : 0 ≤ K s := by
    simp only [hK]; exact integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hGnn _)
  have hmid := hHlc.2 (z, s) (-z, -s) (1 / 2) (by norm_num) (by norm_num)
  have e1 : (1 - 1 / 2 : ℝ) • (z, s) + (1 / 2 : ℝ) • (-z, -s) = ((0 : ℝ), (0 : ℝ)) := by
    ext <;> simp <;> ring
  have e2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have e3 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [e1, e2, hHK, hHL, ← hKs, ← Real.rpow_add' hKnn (by norm_num), e3, Real.rpow_one] at hmid
  -- `P₂(0) = 2 H(0,0)`
  have hP20 : secMoment G 2 0 = 2 * H (0, 0) := by
    have h1 := reflect_shift heven 0 0
    simp only [add_zero, neg_zero] at h1
    have i1 : Integrable (fun y => (max y 0) ^ 2 * G (0, y)) := by
      have := integrable_shift (φ := fun u => (max u 0) ^ 2) hlc hint 0 0 hφ₁ hφ₁b
      simp only [add_zero] at this; exact this
    have i2 : Integrable (fun y => (max (-y) 0) ^ 2 * G (0, y)) := by
      have := integrable_shift (φ := fun u => (max (-u) 0) ^ 2) hlc hint 0 0 hφ₂ hφ₂b
      simp only [add_zero] at this; exact this
    have e : (fun y => y ^ 2 * G (0, y)) =
        fun y => (max y 0) ^ 2 * G (0, y) + (max (-y) 0) ^ 2 * G (0, y) := by
      funext y; rw [← add_mul, ← sq_eq_max_sq_add]
    unfold secMoment
    rw [e, integral_add i1 i2, h1, hH]
    simp only [add_zero]; ring
  -- completing the square: `M(z) ≤ ∫ (y+s)² G(z,y) dy`
  have hcz : centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) z ≤
      secMoment G 2 z + 2 * s * secMoment G 1 z + s ^ 2 * secMoment G 0 z := by
    unfold centMoment
    have h1 : 0 ≤ (secMoment G 1 z + s * secMoment G 0 z) ^ 2 / secMoment G 0 z :=
      div_nonneg (sq_nonneg _) hp.le
    have h2 : (secMoment G 1 z + s * secMoment G 0 z) ^ 2 / secMoment G 0 z =
        secMoment G 1 z ^ 2 / secMoment G 0 z + 2 * s * secMoment G 1 z +
          s ^ 2 * secMoment G 0 z := by
      field_simp; ring
    linarith
  rw [hP20]
  have := hQ s
  linarith

end BNT
