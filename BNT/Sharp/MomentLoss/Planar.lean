/-
# Lemma 6.1 for a normalized nice density

For a nice planar density `G` normalized by `p(0) = G(0,0) = 1` we consider the centered
sections `g₀(y) = G(0, y)`, `g₁(y) = G(r, m(r) + y)` and the reflection `g₂(y) = g₁(-y)
= G(-r, -m(r) + y)`. Their one-sided first moments are values of the function
`H(z, t) = ∫ (y - t)₊ G(z, y) dy`, which is log-concave by Prékopa's theorem; this gives the
coupling `A₁(x) A₂(y) ≤ A₀((x+y)/2)²` of the three profiles. The half masses of `g₁` are bounded
below by an absolute constant, by the bathtub bound `a ≥ P²/2` for the common one-sided first
moment `a` and the Cauchy–Schwarz inequality `a² ≤ P_± M(r) ≤ P_±/2`. The core estimate
`MomentLoss.core` then gives `M(0) - M(r) ≳ (1 - p(r))²`.
-/
import BNT.Deficit.Integrated
import BNT.Sharp.MomentLoss.Level
import BNT.Sharp.MomentLoss.Tail

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace MomentLoss

variable {G : ℝ × ℝ → ℝ}

/-- The section of `G` at `z`, recentered at `t`. -/
def sec (G : ℝ × ℝ → ℝ) (z t : ℝ) : ℝ → ℝ := fun y => G (z, t + y)

lemma integral_sec (G : ℝ × ℝ → ℝ) (z t : ℝ) : ∫ y, sec G z t y = secMoment G 0 z := by
  have := integral_add_left_eq_self (μ := volume) (fun y => G (z, y)) t
  simpa [sec, secMoment] using this

lemma integral_mul_sec (hG : IsNiceDensity G) (z t : ℝ) :
    ∫ y, y * sec G z t y = secMoment G 1 z - t * secMoment G 0 z := by
  have h : ∫ y, y * sec G z t y = ∫ w, (w - t) * G (z, w) := by
    have := integral_add_left_eq_self (μ := volume) (fun w => (w - t) * G (z, w)) t
    simpa [sec] using this
  have e : (fun w => (w - t) * G (z, w)) =
      fun w => w ^ 1 * G (z, w) - t * (w ^ 0 * G (z, w)) := by
    funext w; ring
  rw [h, e, integral_sub (hG.integrable_pow_mul 1 z) ((hG.integrable_pow_mul 0 z).const_mul t),
    integral_const_mul]
  rfl

lemma integral_sq_mul_sec (hG : IsNiceDensity G) (z t : ℝ) :
    ∫ y, y ^ 2 * sec G z t y =
      secMoment G 2 z - 2 * t * secMoment G 1 z + t ^ 2 * secMoment G 0 z := by
  have h : ∫ y, y ^ 2 * sec G z t y = ∫ w, (w - t) ^ 2 * G (z, w) := by
    have := integral_add_left_eq_self (μ := volume) (fun w => (w - t) ^ 2 * G (z, w)) t
    simpa [sec] using this
  have e : (fun w => (w - t) ^ 2 * G (z, w)) =
      fun w => w ^ 2 * G (z, w) - 2 * t * (w ^ 1 * G (z, w)) + t ^ 2 * (w ^ 0 * G (z, w)) := by
    funext w; ring
  have i2 : Integrable (fun w => w ^ 2 * G (z, w)) := hG.integrable_pow_mul 2 z
  have i1 : Integrable (fun w => 2 * t * (w ^ 1 * G (z, w))) :=
    (hG.integrable_pow_mul 1 z).const_mul _
  have i0 : Integrable (fun w => t ^ 2 * (w ^ 0 * G (z, w))) :=
    (hG.integrable_pow_mul 0 z).const_mul _
  have i21 : Integrable (fun w => w ^ 2 * G (z, w) - 2 * t * (w ^ 1 * G (z, w))) := i2.sub i1
  rw [h, e, integral_add i21 i0, integral_sub i2 i1, integral_const_mul, integral_const_mul]
  rfl

lemma integrable_pow_mul_sec (hG : IsNiceDensity G) (z t : ℝ) {k : ℕ} (hk : k ≤ 2) :
    Integrable fun y => y ^ k * sec G z t y := by
  have h : Integrable fun w => (w - t) ^ k * G (z, w) := by
    interval_cases k
    · simpa using hG.integrable_pow_mul 0 z
    · have := (hG.integrable_pow_mul 1 z).sub ((hG.integrable_pow_mul 0 z).const_mul t)
      refine this.congr (ae_of_all _ fun w => ?_)
      simp only [Pi.sub_apply]
      ring
    · have := ((hG.integrable_pow_mul 2 z).sub
        ((hG.integrable_pow_mul 1 z).const_mul (2 * t))).add
        ((hG.integrable_pow_mul 0 z).const_mul (t ^ 2))
      refine this.congr (ae_of_all _ fun w => ?_)
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
  have := h.comp_add_left t
  refine this.congr (ae_of_all _ fun y => ?_)
  simp [sec]

/-- The recentered sections of a nice density with `G(0,0) = 1` are sections. -/
lemma isSection_sec (hG : IsNiceDensity G) (h1 : G 0 = 1) (z t : ℝ) : IsSection (sec G z t) where
  cont := by
    have := hG.continuous
    unfold sec
    fun_prop
  pos := fun y => hG.pos _
  le_one := fun y => h1 ▸ Integ.le_apply_zero hG _
  logConcave := by
    refine ⟨fun y => (hG.pos _).le, fun a b θ h0 h1 => ?_⟩
    have := hG.logConcave.2 (z, t + a) (z, t + b) θ h0 h1
    unfold sec
    convert this using 2
    ext <;> simp <;> ring
  int0 := by simpa using integrable_pow_mul_sec hG z t (k := 0) (by norm_num)
  int1 := by simpa using integrable_pow_mul_sec hG z t (k := 1) (by norm_num)
  int2 := integrable_pow_mul_sec hG z t le_rfl

/-- Reflecting a recentered section of an even density. -/
lemma sec_comp_neg (hG : IsNiceDensity G) (z t : ℝ) :
    (fun y => sec G z t (-y)) = sec G (-z) (-t) := by
  funext y
  have := hG.even (-z, -t + y)
  simp only [Prod.neg_mk, neg_neg, neg_add] at this
  simp only [sec]
  rw [← this]

/-- The one-sided first moments `H(z, t) = ∫ (y - t)₊ G(z, y) dy`. -/
noncomputable def oneSided (G : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ y, max (y - x.2) 0 * G (x.1, y)

/-- The one-sided first moments are log-concave in `(z, t)` by Prékopa's theorem. -/
lemma isLogConcave_oneSided (hG : IsNiceDensity G) : IsLogConcave (oneSided G) := by
  have hlc := hG.logConcave
  have hint := hG.integrable_moment
  have hf : IsLogConcave (fun w : (ℝ × ℝ) × ℝ => max (w.2 - w.1.2) 0 * G (w.1.1, w.2)) := by
    refine IsLogConcave.mul (f := fun w : (ℝ × ℝ) × ℝ => max (w.2 - w.1.2) 0)
      (g := fun w : (ℝ × ℝ) × ℝ => G (w.1.1, w.2)) ?_ ?_
    · refine ⟨fun w => le_max_right _ _, fun a b θ h0 h1 => ?_⟩
      have := isLogConcave_max_zero.2 (a.2 - a.1.2) (b.2 - b.1.2) θ h0 h1
      have e : ((1 - θ) • a + θ • b).2 - ((1 - θ) • a + θ • b).1.2 =
          (1 - θ) • (a.2 - a.1.2) + θ • (b.2 - b.1.2) := by
        simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]; ring
      beta_reduce at this ⊢
      rw [e]
      exact this
    · refine ⟨fun w => hlc.nonneg _, fun a b θ h0 h1 => ?_⟩
      have := hlc.2 (a.1.1, a.2) (b.1.1, b.2) θ h0 h1
      convert this using 2
  have h := IsLogConcave.integral_snd hf fun x =>
    integrable_mul_sec hlc hint x.1 (q := fun y => max (y - x.2) 0) (by fun_prop) (1 + |x.2|)
      (fun y => by
        have h1 : |max (y - x.2) 0| ≤ |y| + |x.2| := by
          rw [abs_of_nonneg (le_max_right _ _)]
          refine max_le ?_ (by positivity)
          have := le_abs_self y
          have := neg_abs_le x.2
          linarith
        have h2 : |y| ≤ 1 + y ^ 2 := by
          have := sq_abs y
          nlinarith [sq_nonneg (|y| - 1), abs_nonneg y]
        have h3 : 0 ≤ |x.2| * y ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
        nlinarith)
  exact h

/-- The one-sided first moments of a recentered section are values of `H`. -/
lemma tailMom_sec (G : ℝ × ℝ → ℝ) (z t s : ℝ) :
    tailMom (sec G z t) s = oneSided G (z, t + s) := by
  have h := integral_add_left_eq_self (μ := volume) (fun w => max (w - (t + s)) 0 * G (z, w)) t
  rw [tailMom_eq_integral_max, oneSided, ← h]
  congr 1
  funext y
  simp only [sec]
  congr 2
  ring

/-- **Matching the two halves.** The Prékopa coupling of the one-sided first moments. -/
lemma coupling (hG : IsNiceDensity G) (r m x y : ℝ) :
    tailMom (sec G r m) x * tailMom (sec G (-r) (-m)) y ≤
      tailMom (sec G 0 0) ((x + y) / 2) ^ 2 := by
  rw [tailMom_sec, tailMom_sec, tailMom_sec]
  have hH := isLogConcave_oneSided hG
  have hmid := hH.2 (r, m + x) (-r, -m + y) (1 / 2) (by norm_num) (by norm_num)
  have e1 : (1 - 1 / 2 : ℝ) • (r, m + x) + (1 / 2 : ℝ) • (-r, -m + y) =
      ((0 : ℝ), 0 + (x + y) / 2) := by
    ext <;> simp <;> ring
  rw [e1] at hmid
  have ha := hH.1 (r, m + x)
  have hb := hH.1 (-r, -m + y)
  have e2 : (oneSided G (r, m + x) ^ (1 - 1 / 2 : ℝ) * oneSided G (-r, -m + y) ^ (1 / 2 : ℝ)) ^ 2
      = oneSided G (r, m + x) * oneSided G (-r, -m + y) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha,
      ← Real.rpow_mul hb]
    norm_num
  rw [← e2]
  exact pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) hmid 2

/-- The absolute constant of Lemma 6.1. -/
noncomputable def lossConst : ℝ := 1 / (4 * (7 + 162 * (7 / (1 / 512 : ℝ) ^ 5)) ^ 2)

lemma lossConst_pos : 0 < lossConst := by
  unfold lossConst
  positivity

/-- **Lemma 6.1** under the normalization `p(0) = G(0,0) = 1`: if `p(r) ≥ 1/2`, then
`M(0) - M(r) ≥ c₀ (1 - p(r))²`. -/
theorem moment_loss_normalized (hG : IsNiceDensity G) (hp0 : secMoment G 0 0 = 1)
    (hΦ : G 0 = 1) {r : ℝ} (hr : 1 / 2 ≤ secMoment G 0 r) :
    lossConst * (1 - secMoment G 0 r) ^ 2 ≤
      centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) 0 -
        centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) r := by
  have hp := hG.secMoment_zero_pos r
  have hp1 : secMoment G 0 r ≤ 1 := by
    rw [← hp0]
    exact hG.isLogConcave_secMoment_zero.le_zero_of_even hG.secMoment_zero_even r
  obtain ⟨m, hm⟩ : ∃ m, m = secMoment G 1 r / secMoment G 0 r := ⟨_, rfl⟩
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) 0 :=
    ⟨_, rfl⟩
  obtain ⟨Mr, hMr⟩ : ∃ Mr, Mr = centMoment (secMoment G 0) (secMoment G 1) (secMoment G 2) r :=
    ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - secMoment G 0 r := ⟨_, rfl⟩
  rw [← hM₀, ← hMr, ← hδ]
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 / 2 := by rw [hδ]; linarith
  -- the three sections
  have s₀ := isSection_sec hG hΦ 0 0
  have s₁ := isSection_sec hG hΦ r m
  have s₂ := isSection_sec hG hΦ (-r) (-m)
  have e₀ : (fun y => sec G 0 0 (-y)) = sec G 0 0 := by simpa using sec_comp_neg hG 0 0
  have e₂ : (fun y => sec G r m (-y)) = sec G (-r) (-m) := sec_comp_neg hG r m
  have e₂' : (fun y => sec G (-r) (-m) (-y)) = sec G r m := by
    simpa using sec_comp_neg hG (-r) (-m)
  -- moments of the sections
  have hI0 : ∫ y, y ^ 2 * sec G 0 0 y = M₀ := by
    rw [integral_sq_mul_sec hG, hM₀]
    simp [centMoment, secMoment_one_zero hG.even]
  have hIr : ∫ y, y ^ 2 * sec G r m y = Mr := by
    rw [integral_sq_mul_sec hG, hMr, hm, centMoment]
    field_simp
    ring
  have hcen : ∫ y, y * sec G r m y = 0 := by
    rw [integral_mul_sec hG, hm]
    field_simp
    ring
  have hMle : Mr ≤ M₀ := by
    rw [hMr, hM₀]
    exact central_section hG.logConcave hG.even hG.integrable_moment r
  have hM0half : M₀ ≤ 1 / 2 := by
    have h := sq_mul_moment_le s₀.logConcave (fun y => congrFun e₀ y) s₀.int0
      (by rw [integral_sec, hp0])
    have h00 : sec G 0 0 0 = 1 := by
      show G ((0 : ℝ), (0 : ℝ) + 0) = 1
      rw [add_zero, Prod.mk_zero_zero]
      exact hΦ
    rw [h00, hI0] at h
    linarith
  -- masses and first moments of the half-lines
  have hP₀ : tailInt (sec G 0 0) 0 = 1 / 2 := by
    have := s₀.tailInt_add_neg
    rw [e₀, integral_sec, hp0] at this
    linarith
  have hsum : tailInt (sec G r m) 0 + tailInt (sec G (-r) (-m)) 0 = 1 - δ := by
    have := s₁.tailInt_add_neg
    rw [e₂, integral_sec] at this
    rw [hδ]
    linarith
  have heq : tailMom (sec G r m) 0 = tailMom (sec G (-r) (-m)) 0 := by
    have := s₁.tailMom_sub_neg
    rw [e₂, hcen] at this
    linarith
  have hL₀ : ∫ u in Iic 0, sec G 0 0 u = 1 / 2 := by
    rw [integral_Iic_eq_tailInt, e₀, hP₀]
  have hL₁ : ∫ u in Iic 0, sec G r m u = tailInt (sec G (-r) (-m)) 0 := by
    rw [integral_Iic_eq_tailInt, e₂]
  have hL₂ : ∫ u in Iic 0, sec G (-r) (-m) u = tailInt (sec G r m) 0 := by
    rw [integral_Iic_eq_tailInt, e₂']
  have hB₀ : tailMom2 (sec G 0 0) 0 = M₀ / 2 := by
    have := s₀.tailMom2_add_neg
    rw [e₀, hI0] at this
    linarith
  have hB : tailMom2 (sec G r m) 0 + tailMom2 (sec G (-r) (-m)) 0 = Mr := by
    have := s₁.tailMom2_add_neg
    rwa [e₂, hIr] at this
  have hq : quarterLoss (tailMom (sec G 0 0)) (tailMom (sec G r m))
      (tailMom (sec G (-r) (-m))) = (M₀ - Mr) / 4 := by
    unfold quarterLoss
    rw [s₀.integral_tailMom, s₁.integral_tailMom, s₂.integral_tailMom, hB₀, ← hB]
    ring
  -- lower bounds for the half masses
  obtain ⟨P₁, hP₁⟩ : ∃ P₁, P₁ = tailInt (sec G r m) 0 := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P₂, P₂ = tailInt (sec G (-r) (-m)) 0 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = tailMom (sec G r m) 0 := ⟨_, rfl⟩
  have hP₁pos : 0 < P₁ := hP₁ ▸ tailInt_pos s₁.pos s₁.int0 0
  have hP₂pos : 0 < P₂ := hP₂ ▸ tailInt_pos s₂.pos s₂.int0 0
  have hmin : 0 < min P₁ P₂ := lt_min hP₁pos hP₂pos
  have ha₁ : P₁ ^ 2 / 2 < a := by
    rw [hP₁, ha]
    exact (s₁.isProfile hmin (hP₁ ▸ min_le_left _ _)
      (by rw [hL₁, ← hP₂]; exact min_le_right _ _)).sq_lt_apply_zero
  have ha₂ : P₂ ^ 2 / 2 < a := by
    rw [hP₂, ha, heq]
    exact (s₂.isProfile hmin (hP₂ ▸ min_le_right _ _)
      (by rw [hL₂, ← hP₁]; exact min_le_left _ _)).sq_lt_apply_zero
  have hB₁0 : 0 ≤ tailMom2 (sec G r m) 0 := tailMom2_nonneg (fun y => (s₁.pos y).le) 0
  have hB₂0 : 0 ≤ tailMom2 (sec G (-r) (-m)) 0 := tailMom2_nonneg (fun y => (s₂.pos y).le) 0
  have hcs₁ : a ^ 2 ≤ P₁ * (1 / 2) := by
    have h := tailMom_sq_le s₁.pos s₁.int0 s₁.int1 s₁.int2
    rw [← ha, ← hP₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hP₁pos.le)
  have hcs₂ : a ^ 2 ≤ P₂ * (1 / 2) := by
    have h := tailMom_sq_le s₂.pos s₂.int0 s₂.int1 s₂.int2
    rw [← heq, ← ha, ← hP₂] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hP₂pos.le)
  have hPsum : 1 / 2 ≤ P₁ + P₂ := by rw [hP₁, hP₂, hsum]; linarith
  have ha32 : 1 / 32 < a := by
    rcases le_total P₁ P₂ with h | h
    · have h4 : 1 / 4 ≤ P₂ := by linarith
      have : (1 / 4 : ℝ) ^ 2 ≤ P₂ ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
      linarith
    · have h4 : 1 / 4 ≤ P₁ := by linarith
      have : (1 / 4 : ℝ) ^ 2 ≤ P₁ ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
      linarith
  have ha2 : (1 / 32 : ℝ) ^ 2 < a ^ 2 := pow_lt_pow_left₀ ha32 (by norm_num) (by norm_num)
  have hc₁ : 1 / 512 ≤ P₁ := by linarith
  have hc₂ : 1 / 512 ≤ P₂ := by linarith
  -- the three profiles and the core estimate
  have h₀ := s₀.isProfile (c := 1 / 512) (by norm_num) (by rw [hP₀]; norm_num)
    (by rw [hL₀]; norm_num)
  have h₁ := s₁.isProfile (c := 1 / 512) (by norm_num) (hP₁ ▸ hc₁) (by rw [hL₁, ← hP₂]; exact hc₂)
  have h₂ := s₂.isProfile (c := 1 / 512) (by norm_num) (hP₂ ▸ hc₂) (by rw [hL₂, ← hP₁]; exact hc₁)
  have hcore : ∀ ε : ℝ, 0 < ε → ε ≤ (1 / 512 : ℝ) ^ 2 / 8 → (M₀ - Mr) / 4 ≤ ε ^ 4 / 4 →
      δ ≤ (7 + 162 * (7 / (1 / 512 : ℝ) ^ 5)) * ε ^ 2 := fun ε hε hεc hE =>
    core h₀ h₁ h₂ heq (fun x y _ _ => coupling hG r m x y) hP₀ hsum hε hεc (hq ▸ hE)
  -- choice of `ε`
  obtain ⟨C, hC⟩ : ∃ C, C = 7 + 162 * (7 / (1 / 512 : ℝ) ^ 5) := ⟨_, rfl⟩
  have hCbig : (2 : ℝ) ^ 40 ≤ C := by rw [hC]; norm_num
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) hCbig
  have hloss : lossConst = 1 / (4 * C ^ 2) := by rw [lossConst, hC]
  rw [← hC] at hcore
  rw [hloss]
  by_contra hlt
  rw [not_le] at hlt
  have hδpos : 0 < δ := by
    rcases hδ0.eq_or_lt with h | h
    · rw [← h] at hlt
      norm_num at hlt
      linarith
    · exact h
  obtain ⟨ε, hε⟩ : ∃ ε, ε = Real.sqrt (δ / (2 * C)) := ⟨_, rfl⟩
  have hε2 : ε ^ 2 = δ / (2 * C) := by rw [hε]; exact Real.sq_sqrt (by positivity)
  have hεpos : 0 < ε := by rw [hε]; exact Real.sqrt_pos.2 (by positivity)
  have hεc : ε ≤ (1 / 512 : ℝ) ^ 2 / 8 := by
    rw [hε]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) / 2 ≤ ((1 / 512 : ℝ) ^ 2 / 8) ^ 2 * (2 * 2 ^ 40) := by norm_num
    nlinarith
  have hε4 : ε ^ 4 = 1 / (4 * C ^ 2) * δ ^ 2 := by
    have : ε ^ 4 = (ε ^ 2) ^ 2 := by ring
    rw [this, hε2]
    field_simp
    ring
  have h := hcore ε hεpos hεc (by rw [hε4]; linarith)
  rw [hε2] at h
  have e : C * (δ / (2 * C)) = δ / 2 := by field_simp
  rw [e] at h
  linarith

end MomentLoss

end BNT
