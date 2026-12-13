/-
# One-sided moments of a one-dimensional section

For a positive, continuous, log-concave function `g ≤ 1` on `ℝ` with finite second moment (a
*section*, `IsSection`) we consider the tail mass `tailInt g s = ∫_{y > s} g`, the one-sided
first moment `tailMom g s = ∫ (y - s)₊ g(y) dy` and the one-sided second moment
`tailMom2 g s = ∫ (y - s)₊² g(y) dy`. We prove

* `tailMom' = -tailInt`, `tailInt' = -g`, `tailMom2' = -2 tailMom`, and
  `∫₀^∞ tailMom g = tailMom2 g 0 / 2`;
* the one-sided Lipschitz bounds `g(y) - g(x) ≤ (y - x) / ∫_{u ≤ x} g` and
  `g(x) - g(y) ≤ (y - x) / ∫_{u > y} g` for `x ≤ y` (the tangent line to `log g` at a point with
  positive slope `k` forces `g` to decay like `e^{-k|u - x|}` to the left of `x`);
* consequently `(tailMom g, tailInt g, g)` is a profile in the sense of `IsProfile`
  (`IsSection.isProfile`).
-/
import BNT.NiceDensity
import BNT.Sharp.MomentLoss.Profile

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace MomentLoss

/-- The tail integral `∫_{y > s} h(y) dy`. -/
noncomputable def tailInt (h : ℝ → ℝ) (s : ℝ) : ℝ := ∫ y in Ioi s, h y

/-- The one-sided first moment `∫_{y > s} (y - s) g(y) dy = ∫ (y - s)₊ g(y) dy`. -/
noncomputable def tailMom (g : ℝ → ℝ) (s : ℝ) : ℝ := ∫ y in Ioi s, (y - s) * g y

/-- The one-sided second moment `∫_{y > s} (y - s)² g(y) dy`. -/
noncomputable def tailMom2 (g : ℝ → ℝ) (s : ℝ) : ℝ := ∫ y in Ioi s, (y - s) ^ 2 * g y

section TailInt

variable {h : ℝ → ℝ}

lemma tailInt_eq (hi : Integrable h) (s : ℝ) :
    tailInt h s = tailInt h 0 - ∫ y in (0 : ℝ)..s, h y := by
  have := intervalIntegral.integral_Ioi_sub_Ioi' (a := 0) (b := s) hi.integrableOn hi.integrableOn
  unfold tailInt
  linarith

lemma hasDerivAt_tailInt (hc : Continuous h) (hi : Integrable h) (s : ℝ) :
    HasDerivAt (tailInt h) (-h s) s := by
  have e : tailInt h = fun s => tailInt h 0 - ∫ y in (0 : ℝ)..s, h y := funext (tailInt_eq hi)
  rw [e]
  exact ((hc.integral_hasStrictDerivAt 0 s).hasDerivAt).const_sub _

lemma tendsto_tailInt (hi : Integrable h) : Tendsto (tailInt h) atTop (𝓝 0) := by
  have e : tailInt h = fun s => tailInt h 0 - ∫ y in (0 : ℝ)..s, h y := funext (tailInt_eq hi)
  have := (intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn tendsto_id).const_sub
    (tailInt h 0)
  rw [e]
  simpa [tailInt] using this

lemma tailInt_pos (hpos : ∀ y, 0 < h y) (hi : Integrable h) (s : ℝ) : 0 < tailInt h s := by
  unfold tailInt
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun u => (hpos u).le) hi.integrableOn]
  have : Function.support h = univ := by
    ext u; simp [(hpos u).ne']
  rw [this, univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Splitting an integral over `ℝ` into the two half-lines. -/
lemma integral_eq_Ioi_add_Ioi_neg (hi : Integrable h) :
    ∫ y, h y = (∫ y in Ioi 0, h y) + ∫ y in Ioi 0, h (-y) := by
  rw [integral_comp_neg_Ioi, neg_zero, add_comm]
  exact (intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn).symm

/-- The mass of the left half-line is the tail mass of the reflected function. -/
lemma integral_Iic_eq_tailInt (h : ℝ → ℝ) : ∫ u in Iic 0, h u = tailInt (fun y => h (-y)) 0 := by
  unfold tailInt
  rw [integral_comp_neg_Ioi, neg_zero]

end TailInt

section Moments

variable {g : ℝ → ℝ}

lemma tailMom_eq (h0 : Integrable g) (h1 : Integrable fun y => y * g y) (s : ℝ) :
    tailMom g s = tailInt (fun y => y * g y) s - s * tailInt g s := by
  have i1 : Integrable (fun y => y * g y) (volume.restrict (Ioi s)) := h1.integrableOn
  have i0 : Integrable (fun y => s * g y) (volume.restrict (Ioi s)) :=
    (h0.const_mul s).integrableOn
  unfold tailMom tailInt
  rw [← integral_const_mul, ← integral_sub i1 i0]
  congr 1
  funext y
  ring

lemma tailMom2_eq (h0 : Integrable g) (h1 : Integrable fun y => y * g y)
    (h2 : Integrable fun y => y ^ 2 * g y) (s : ℝ) :
    tailMom2 g s = tailInt (fun y => y ^ 2 * g y) s - 2 * s * tailInt (fun y => y * g y) s +
      s ^ 2 * tailInt g s := by
  have i2 : Integrable (fun y => y ^ 2 * g y) (volume.restrict (Ioi s)) := h2.integrableOn
  have i1 : Integrable (fun y => 2 * s * (y * g y)) (volume.restrict (Ioi s)) :=
    (h1.const_mul (2 * s)).integrableOn
  have i0 : Integrable (fun y => s ^ 2 * g y) (volume.restrict (Ioi s)) :=
    (h0.const_mul (s ^ 2)).integrableOn
  have i21 : Integrable (fun y => y ^ 2 * g y - 2 * s * (y * g y)) (volume.restrict (Ioi s)) :=
    i2.sub i1
  unfold tailMom2 tailInt
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i2 i1,
    ← integral_add i21 i0]
  congr 1
  funext y
  ring

lemma hasDerivAt_tailMom (hc : Continuous g) (h0 : Integrable g)
    (h1 : Integrable fun y => y * g y) (s : ℝ) :
    HasDerivAt (tailMom g) (-tailInt g s) s := by
  have e : tailMom g = fun s => tailInt (fun y => y * g y) s - s * tailInt g s :=
    funext (tailMom_eq h0 h1)
  have hd := (hasDerivAt_tailInt (h := fun y => y * g y) (by fun_prop) h1 s).sub
    ((hasDerivAt_id' s).mul (hasDerivAt_tailInt hc h0 s))
  rw [e]
  convert hd using 1
  ring

lemma hasDerivAt_tailMom2 (hc : Continuous g) (h0 : Integrable g)
    (h1 : Integrable fun y => y * g y) (h2 : Integrable fun y => y ^ 2 * g y) (s : ℝ) :
    HasDerivAt (tailMom2 g) (-2 * tailMom g s) s := by
  have e : tailMom2 g = fun s => tailInt (fun y => y ^ 2 * g y) s -
      2 * s * tailInt (fun y => y * g y) s + s ^ 2 * tailInt g s :=
    funext (tailMom2_eq h0 h1 h2)
  have hd := ((hasDerivAt_tailInt (h := fun y => y ^ 2 * g y) (by fun_prop) h2 s).sub
    (((hasDerivAt_id' s).const_mul 2).mul
      (hasDerivAt_tailInt (h := fun y => y * g y) (by fun_prop) h1 s))).add
    (((hasDerivAt_id' s).pow 2).mul (hasDerivAt_tailInt hc h0 s))
  rw [e]
  convert hd using 1
  rw [tailMom_eq h0 h1]
  simp
  ring

lemma tailMom_nonneg (hg : ∀ y, 0 ≤ g y) (s : ℝ) : 0 ≤ tailMom g s :=
  setIntegral_nonneg measurableSet_Ioi fun y hy => mul_nonneg (sub_nonneg.2 (le_of_lt hy)) (hg y)

lemma tailMom2_nonneg (hg : ∀ y, 0 ≤ g y) (s : ℝ) : 0 ≤ tailMom2 g s :=
  setIntegral_nonneg measurableSet_Ioi fun y _ => mul_nonneg (sq_nonneg _) (hg y)

lemma tendsto_tailMom (hg : ∀ y, 0 ≤ g y) (h0 : Integrable g)
    (h1 : Integrable fun y => y * g y) : Tendsto (tailMom g) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_tailInt h1)
    (Eventually.of_forall fun s => tailMom_nonneg hg s) ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [tailMom_eq h0 h1]
  have : 0 ≤ s * tailInt g s :=
    mul_nonneg hs (setIntegral_nonneg measurableSet_Ioi fun y _ => hg y)
  linarith

lemma tendsto_tailMom2 (hg : ∀ y, 0 ≤ g y) (h0 : Integrable g)
    (h1 : Integrable fun y => y * g y) (h2 : Integrable fun y => y ^ 2 * g y) :
    Tendsto (tailMom2 g) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_tailInt h2)
    (Eventually.of_forall fun s => tailMom2_nonneg hg s) ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  have i2 : IntegrableOn (fun y => (y - s) ^ 2 * g y) (Ioi s) := by
    have : (fun y => (y - s) ^ 2 * g y) =
        fun y => y ^ 2 * g y - 2 * s * (y * g y) + s ^ 2 * g y := by
      funext y; ring
    rw [this]
    exact ((h2.sub (h1.const_mul _)).add (h0.const_mul _)).integrableOn
  refine setIntegral_mono_on i2 h2.integrableOn measurableSet_Ioi fun y hy => ?_
  have hy' : s < y := hy
  exact mul_le_mul_of_nonneg_right (by nlinarith) (hg y)

/-- `tailMom g` is integrable on `(0, ∞)`. -/
lemma integrableOn_tailMom (hc : Continuous g) (hg : ∀ y, 0 ≤ g y) (h0 : Integrable g)
    (h1 : Integrable fun y => y * g y) (h2 : Integrable fun y => y ^ 2 * g y) :
    IntegrableOn (tailMom g) (Ioi 0) := by
  have h := integrableOn_Ioi_deriv_of_nonpos' (g := tailMom2 g)
    (g' := fun s => -2 * tailMom g s) (a := 0)
    (fun s _ => hasDerivAt_tailMom2 hc h0 h1 h2 s)
    (fun s _ => by have := tailMom_nonneg hg s; linarith) (tendsto_tailMom2 hg h0 h1 h2)
  have h' := h.const_mul (-1 / 2)
  refine h'.congr (ae_of_all _ fun s => ?_)
  ring

/-- `∫₀^∞ tailMom g = tailMom2 g 0 / 2`. -/
lemma integral_tailMom (hc : Continuous g) (hg : ∀ y, 0 ≤ g y) (h0 : Integrable g)
    (h1 : Integrable fun y => y * g y) (h2 : Integrable fun y => y ^ 2 * g y) :
    ∫ s in Ioi 0, tailMom g s = tailMom2 g 0 / 2 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonpos' (g := tailMom2 g)
    (g' := fun s => -2 * tailMom g s) (a := 0)
    (fun s _ => hasDerivAt_tailMom2 hc h0 h1 h2 s)
    (fun s _ => by have := tailMom_nonneg hg s; linarith) (tendsto_tailMom2 hg h0 h1 h2)
  rw [integral_const_mul] at h
  linarith

/-- The one-sided first moment as an integral over the line. -/
lemma tailMom_eq_integral_max (g : ℝ → ℝ) (s : ℝ) :
    tailMom g s = ∫ y, max (y - s) 0 * g y := by
  unfold tailMom
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  funext y
  by_cases hy : y ∈ Ioi s
  · rw [indicator_of_mem hy, max_eq_left (sub_nonneg.2 (le_of_lt hy))]
  · rw [indicator_of_notMem hy, max_eq_right (sub_nonpos.2 (not_lt.1 hy)), zero_mul]

/-- Cauchy–Schwarz on the half-line: `(∫₀^∞ y g)² ≤ (∫₀^∞ g) (∫₀^∞ y² g)`. -/
lemma tailMom_sq_le (hg : ∀ y, 0 < g y) (h0 : Integrable g) (h1 : Integrable fun y => y * g y)
    (h2 : Integrable fun y => y ^ 2 * g y) :
    tailMom g 0 ^ 2 ≤ tailInt g 0 * tailMom2 g 0 := by
  have hP := tailInt_pos hg h0 0
  obtain ⟨t, ht⟩ : ∃ t, t = tailMom g 0 / tailInt g 0 := ⟨_, rfl⟩
  have key : 0 ≤ ∫ y in Ioi (0 : ℝ), (y - t) ^ 2 * g y :=
    setIntegral_nonneg measurableSet_Ioi fun y _ => mul_nonneg (sq_nonneg _) (hg y).le
  have i2 : Integrable (fun y => y ^ 2 * g y) (volume.restrict (Ioi 0)) := h2.integrableOn
  have i1 : Integrable (fun y => 2 * t * (y * g y)) (volume.restrict (Ioi 0)) :=
    (h1.const_mul (2 * t)).integrableOn
  have i0 : Integrable (fun y => t ^ 2 * g y) (volume.restrict (Ioi 0)) :=
    (h0.const_mul (t ^ 2)).integrableOn
  have e : (fun y => (y - t) ^ 2 * g y) =
      fun y => y ^ 2 * g y - 2 * t * (y * g y) + t ^ 2 * g y := by
    funext y; ring
  have eA : tailMom g 0 = ∫ y in Ioi (0 : ℝ), y * g y := by simp [tailMom]
  have eB : tailMom2 g 0 = ∫ y in Ioi (0 : ℝ), y ^ 2 * g y := by simp [tailMom2]
  have i21 : Integrable (fun y => y ^ 2 * g y - 2 * t * (y * g y)) (volume.restrict (Ioi 0)) :=
    i2.sub i1
  rw [e, integral_add i21 i0, integral_sub i2 i1, integral_const_mul,
    integral_const_mul, ← eA, ← eB] at key
  have hkey : 0 ≤ tailMom2 g 0 - 2 * t * tailMom g 0 + t ^ 2 * tailInt g 0 := key
  have hA : tailMom g 0 = t * tailInt g 0 := by rw [ht]; field_simp
  rw [hA] at hkey ⊢
  nlinarith

end Moments

/-! ### Lipschitz bounds for log-concave functions -/

/-- For a positive log-concave `g ≤ 1` and `x ≤ y`: `g(y) - g(x) ≤ (y - x) / ∫_{u ≤ x} g`. -/
lemma sub_le_div_integral_Iic {g : ℝ → ℝ} (hlc : IsLogConcave g) (hpos : ∀ y, 0 < g y)
    (hle : ∀ y, g y ≤ 1) (hint : Integrable g) {x y : ℝ} (hxy : x ≤ y) :
    g y - g x ≤ (y - x) / ∫ u in Iic x, g u := by
  have hM : 0 < ∫ u in Iic x, g u := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun u => (hpos u).le)
      hint.integrableOn]
    have : Function.support g = univ := by
      ext u; simp [(hpos u).ne']
    rw [this, univ_inter, Real.volume_Iic]
    exact ENNReal.zero_lt_top
  rcases le_or_gt (g y) (g x) with hyx | hyx
  · exact (sub_nonpos.2 hyx).trans (div_nonneg (sub_nonneg.2 hxy) hM.le)
  have hxy' : x < y := lt_of_le_of_ne hxy fun h => by
    rw [h] at hyx; exact lt_irrefl _ hyx
  have hconc := concaveOn_log_of_isLogConcave hlc hpos
  obtain ⟨k, hk⟩ : ∃ k, k = (Real.log (g y) - Real.log (g x)) / (y - x) := ⟨_, rfl⟩
  have hk0 : 0 < k := by
    rw [hk]
    exact div_pos (sub_pos.2 (Real.log_lt_log (hpos x) hyx)) (sub_pos.2 hxy')
  -- exponential decay to the left of `x`
  have hbd : ∀ u ∈ Iic x, g u ≤ g x * Real.exp (-(k * x)) * Real.exp (k * u) := by
    intro u hu
    rcases eq_or_lt_of_le (mem_Iic.1 hu) with rfl | hux
    · rw [mul_assoc, ← Real.exp_add]
      simp
    · have h1 := hconc.slope_anti_adjacent (mem_univ u) (mem_univ y) hux hxy'
      rw [← hk, le_div_iff₀ (sub_pos.2 hux)] at h1
      have h2 : Real.log (g u) ≤ Real.log (g x) + (-(k * x) + k * u) := by linarith
      have h3 := Real.exp_le_exp.2 h2
      rw [Real.exp_log (hpos u), Real.exp_add, Real.exp_log (hpos x), Real.exp_add] at h3
      linarith
  have hI : ∫ u in Iic x, g u ≤ g x / k := by
    have h1 : ∫ u in Iic x, g u ≤ ∫ u in Iic x, g x * Real.exp (-(k * x)) * Real.exp (k * u) :=
      setIntegral_mono_on hint.integrableOn ((integrableOn_exp_mul_Iic hk0 x).const_mul _)
        measurableSet_Iic hbd
    rw [integral_const_mul, integral_exp_mul_Iic hk0] at h1
    have h2 : g x * Real.exp (-(k * x)) * (Real.exp (k * x) / k) = g x / k := by
      rw [mul_assoc, ← mul_div_assoc, ← Real.exp_add]
      simp [div_eq_mul_inv]
    linarith
  have hkM : k * ∫ u in Iic x, g u ≤ 1 := by
    have : k * ∫ u in Iic x, g u ≤ k * (g x / k) := mul_le_mul_of_nonneg_left hI hk0.le
    rw [mul_div_cancel₀ _ hk0.ne'] at this
    linarith [hle x]
  have hgx : g x = g y * Real.exp (-(k * (y - x))) := by
    have : k * (y - x) = Real.log (g y) - Real.log (g x) := by
      rw [hk]; field_simp [sub_ne_zero.2 hxy'.ne']
    rw [this, neg_sub, Real.exp_sub, Real.exp_log (hpos x), Real.exp_log (hpos y)]
    field_simp [(hpos y).ne']
  have hkxy : 0 ≤ k * (y - x) := mul_nonneg hk0.le (sub_nonneg.2 hxy)
  have h4 := Real.add_one_le_exp (-(k * (y - x)))
  have h4' : Real.exp (-(k * (y - x))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 : g y - g x ≤ k * (y - x) := by
    have : g y * (1 - Real.exp (-(k * (y - x)))) ≤ 1 * (k * (y - x)) :=
      mul_le_mul (hle y) (by linarith) (by linarith) zero_le_one
    rw [hgx]
    linarith
  rw [le_div_iff₀ hM]
  calc (g y - g x) * ∫ u in Iic x, g u ≤ k * (y - x) * ∫ u in Iic x, g u :=
        mul_le_mul_of_nonneg_right h5 hM.le
    _ = (y - x) * (k * ∫ u in Iic x, g u) := by ring
    _ ≤ (y - x) * 1 := mul_le_mul_of_nonneg_left hkM (sub_nonneg.2 hxy)
    _ = y - x := mul_one _

lemma isLogConcave_comp_neg {g : ℝ → ℝ} (hlc : IsLogConcave g) :
    IsLogConcave fun u => g (-u) := by
  refine ⟨fun u => hlc.1 _, fun a b θ h0 h1 => ?_⟩
  have := hlc.2 (-a) (-b) θ h0 h1
  simp only [smul_eq_mul] at this ⊢
  convert this using 2
  ring

/-- For a positive log-concave `g ≤ 1` and `x ≤ y`: `g(x) - g(y) ≤ (y - x) / ∫_{u > y} g`. -/
lemma sub_le_div_integral_Ioi {g : ℝ → ℝ} (hlc : IsLogConcave g) (hpos : ∀ y, 0 < g y)
    (hle : ∀ y, g y ≤ 1) (hint : Integrable g) {x y : ℝ} (hxy : x ≤ y) :
    g x - g y ≤ (y - x) / ∫ u in Ioi y, g u := by
  have h := sub_le_div_integral_Iic (g := fun u => g (-u)) (isLogConcave_comp_neg hlc)
    (fun u => hpos _) (fun u => hle _) hint.comp_neg (neg_le_neg hxy)
  rw [integral_comp_neg_Iic] at h
  simp only [neg_neg] at h
  convert h using 2
  ring

/-! ### Sections and their profiles -/

/-- A *section*: a positive, continuous, log-concave function bounded by `1` with finite second
moment. -/
structure IsSection (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  pos : ∀ y, 0 < g y
  le_one : ∀ y, g y ≤ 1
  logConcave : IsLogConcave g
  int0 : Integrable g
  int1 : Integrable fun y => y * g y
  int2 : Integrable fun y => y ^ 2 * g y

namespace IsSection

variable {g : ℝ → ℝ} (hg : IsSection g)
include hg

/-- The reflection of a section is a section. -/
lemma neg : IsSection fun y => g (-y) where
  cont := hg.cont.comp continuous_neg
  pos := fun y => hg.pos _
  le_one := fun y => hg.le_one _
  logConcave := isLogConcave_comp_neg hg.logConcave
  int0 := hg.int0.comp_neg
  int1 := by
    have := hg.int1.comp_neg.neg
    refine this.congr (ae_of_all _ fun y => ?_)
    simp
  int2 := by
    have := hg.int2.comp_neg
    refine this.congr (ae_of_all _ fun y => ?_)
    simp

/-- The profile of a section whose masses on both sides of `0` are at least `c`. -/
theorem isProfile {c : ℝ} (hc : 0 < c) (h1 : c ≤ tailInt g 0) (h2 : c ≤ ∫ u in Iic 0, g u) :
    IsProfile (tailMom g) (tailInt g) g c where
  hasDerivAt_A := hasDerivAt_tailMom hg.cont hg.int0 hg.int1
  hasDerivAt_P := hasDerivAt_tailInt hg.cont hg.int0
  g_nonneg := fun s => (hg.pos s).le
  g_le_one := hg.le_one
  P_pos := tailInt_pos hg.pos hg.int0
  tendsto_A := tendsto_tailMom (fun y => (hg.pos y).le) hg.int0 hg.int1
  integrableOn_A := integrableOn_tailMom hg.cont (fun y => (hg.pos y).le) hg.int0 hg.int1 hg.int2
  c_pos := hc
  c_le := h1
  lip := by
    intro v hv
    have hv0 : 0 ≤ v := hv.1
    have hup := sub_le_div_integral_Iic hg.logConcave hg.pos hg.le_one hg.int0 hv0
    have hdown := sub_le_div_integral_Ioi hg.logConcave hg.pos hg.le_one hg.int0 hv0
    rw [sub_zero] at hup hdown
    have hPv : c / 2 ≤ ∫ u in Ioi v, g u := by
      have e := tailInt_eq hg.int0 v
      have hle : ∫ y in (0 : ℝ)..v, g y ≤ ∫ _y in (0 : ℝ)..v, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hv0 (hg.cont.intervalIntegrable _ _)
          intervalIntegrable_const fun y _ => hg.le_one y
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle
      have : tailInt g v = ∫ u in Ioi v, g u := rfl
      linarith [hv.2]
    have h3 : v / ∫ u in Iic 0, g u ≤ 2 / c * v := by
      rw [div_le_iff₀ (hc.trans_le h2)]
      have : v ≤ 2 / c * v * c := by
        have : 2 / c * v * c = 2 * v := by field_simp
        linarith
      exact this.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h4 : v / ∫ u in Ioi v, g u ≤ 2 / c * v := by
      rw [div_le_iff₀ ((half_pos hc).trans_le hPv)]
      calc v = 2 / c * v * (c / 2) := by field_simp
        _ ≤ 2 / c * v * ∫ u in Ioi v, g u := mul_le_mul_of_nonneg_left hPv (by positivity)
    rw [abs_le]
    constructor <;> linarith

lemma integral_tailMom : ∫ s in Ioi 0, tailMom g s = tailMom2 g 0 / 2 :=
  MomentLoss.integral_tailMom hg.cont (fun y => (hg.pos y).le) hg.int0 hg.int1 hg.int2

/-- The masses of the two half-lines add up to the total mass. -/
lemma tailInt_add_neg : tailInt g 0 + tailInt (fun y => g (-y)) 0 = ∫ y, g y :=
  (integral_eq_Ioi_add_Ioi_neg hg.int0).symm

/-- The two one-sided first moments at `0` differ by the first moment. -/
lemma tailMom_sub_neg : tailMom g 0 - tailMom (fun y => g (-y)) 0 = ∫ y, y * g y := by
  have h := integral_eq_Ioi_add_Ioi_neg hg.int1
  have e1 : tailMom g 0 = ∫ y in Ioi (0 : ℝ), y * g y := by simp [tailMom]
  have e2 : tailMom (fun y => g (-y)) 0 = -∫ y in Ioi (0 : ℝ), -y * g (-y) := by
    rw [← integral_neg]
    simp [tailMom]
  rw [h, e1, e2]
  ring

/-- The two one-sided second moments at `0` add up to the second moment. -/
lemma tailMom2_add_neg : tailMom2 g 0 + tailMom2 (fun y => g (-y)) 0 = ∫ y, y ^ 2 * g y := by
  have h := integral_eq_Ioi_add_Ioi_neg hg.int2
  have e1 : tailMom2 g 0 = ∫ y in Ioi (0 : ℝ), y ^ 2 * g y := by simp [tailMom2]
  have e2 : tailMom2 (fun y => g (-y)) 0 = ∫ y in Ioi (0 : ℝ), (-y) ^ 2 * g (-y) := by
    simp [tailMom2]
  rw [h, e1, e2]

end IsSection

end MomentLoss

end BNT
