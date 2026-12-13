/-
# Second moments of a planar density and the bound on the covariance determinant

For an even log-concave density `F` on `ℝ²` with covariance matrix `Σ`:
* `Var(Z + tY) = Σ₁₁ + 2 t Σ₁₂ + t² Σ₂₂` (`integral_sq_lineDensity`), and `det Σ > 0`;
* `Var(Z + tY) ≥ 1 / (12 p_t(0)²)` where `p_t` is the density of `Z + tY` (from (5.9));
* for a regularized pair, `F(0) √(det Σ) ≤ π/4` (Lemma 5.2).

The proof of the last bound follows the paper but parametrizes lines through the origin by their
slope `t` instead of an angle: `∫_ℝ ∫_ℝ |y| F(-ty, y) dy dt = 1`, the line integral
`∫ F(-ty, y) dy` is `p_t(0)`, log-concavity along each ray gives
`F(0) ∫_0^∞ y F(-ty, y) dy ≤ (∫_0^∞ F(-ty, y) dy)²`, and `∫ dt / Var(Z + tY) = π / √(det Σ)`.
-/
import BNT.Deficit.Defs
import BNT.Deficit.DensityBounds
import BNT.Regular
import BNT.Marginal

open MeasureTheory Real Set Filter Topology
open scoped Convolution

namespace BNT

namespace Det

/-- The integral of an odd function on `ℝ` vanishes. -/
lemma integral_eq_zero_of_odd {f : ℝ → ℝ} (hf : ∀ z, f (-z) = -f z) : ∫ z, f z = 0 := by
  have h : ∫ z, f z = -∫ z, f z :=
    calc ∫ z, f z = ∫ z, f (-z) := (integral_neg_eq_self f volume).symm
      _ = ∫ z, -f z := by simp_rw [hf]
      _ = -∫ z, f z := integral_neg _
  linarith

/-- The density with swapped coordinates. -/
lemma isEvenLogConcaveDensity_swap {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F) :
    IsEvenLogConcaveDensity (fun x => F x.swap) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hF.logConcave.comp_linearMap ((LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ))
    convert this using 1
    funext x
    rfl
  · have h := hF.integrable
    rw [Measure.volume_eq_prod] at h ⊢
    exact h.swap
  · rw [Measure.volume_eq_prod, integral_prod_swap (fun x => F x), ← Measure.volume_eq_prod]
    exact hF.integral_eq_one
  · intro x
    simpa using hF.even x.swap

/-- `∫ dt / (a + 2bt + ct²) = π / √(ac - b²)`. -/
lemma integral_inv_quadratic {a b c : ℝ} (hc : 0 < c) (hD : 0 < a * c - b ^ 2) :
    Integrable (fun t => (a + 2 * t * b + t ^ 2 * c)⁻¹) ∧
      ∫ t, (a + 2 * t * b + t ^ 2 * c)⁻¹ = π / Real.sqrt (a * c - b ^ 2) := by
  set D := a * c - b ^ 2 with hDdef
  set r := Real.sqrt D with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hD
  have hrr : r ^ 2 = D := Real.sq_sqrt hD.le
  have hk : c / r ≠ 0 := (div_pos hc hr0).ne'
  have key : ∀ t, (a + 2 * t * b + t ^ 2 * c)⁻¹ = c / D * (1 + (c / r * t + b / r) ^ 2)⁻¹ := by
    intro t
    have hcV : c * (a + 2 * t * b + t ^ 2 * c) = (c * t + b) ^ 2 + D := by rw [hDdef]; ring
    have hV : 0 < a + 2 * t * b + t ^ 2 * c := by
      have : 0 < c * (a + 2 * t * b + t ^ 2 * c) := by rw [hcV]; positivity
      exact pos_of_mul_pos_right this hc.le
    have e1 : c / r * t + b / r = (c * t + b) / r := by field_simp
    have e2 : 1 + ((c * t + b) / r) ^ 2 = c * (a + 2 * t * b + t ^ 2 * c) / D := by
      rw [div_pow, hrr, hcV]; field_simp; ring
    rw [e1, e2, inv_div]
    field_simp
  have hf : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq
  have hint : Integrable fun t => (1 + (c / r * t + b / r) ^ 2)⁻¹ :=
    (hf.comp_add_right (b / r)).comp_mul_left' hk
  have hI : ∫ t, (1 + (c / r * t + b / r) ^ 2)⁻¹ = r / c * π := by
    have := Measure.integral_comp_mul_left (fun u => (1 + (u + b / r) ^ 2)⁻¹) (c / r)
    rw [this, integral_add_right_eq_self (fun u => (1 + u ^ 2)⁻¹) (b / r),
      integral_univ_inv_one_add_sq, inv_div, abs_of_pos (div_pos hr0 hc), smul_eq_mul]
  refine ⟨(hint.const_mul (c / D)).congr (ae_of_all _ fun t => (key t).symm), ?_⟩
  simp_rw [key]
  rw [integral_const_mul, hI, ← hrr]
  field_simp

/-- `∫_t ∫_y |y| F(-ty, y) dy dt = 1`. -/
lemma integral_abs_mul_ray {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F)
    (hc : Continuous F) : ∫ t, ∫ y, |y| * F (-(t * y), y) = 1 := by
  set H : ℝ × ℝ → ℝ := fun x => |x.2| * F (-(x.1 * x.2), x.2) with hH
  have hHc : Continuous H := by
    simp only [hH]
    fun_prop
  have hFi := hF.integrable
  rw [Measure.volume_eq_prod] at hFi
  have hsec : ∀ᵐ y : ℝ, Integrable (fun z => F (z, y)) := hFi.prod_left_ae
  have hne : ∀ᵐ y : ℝ, y ≠ 0 := by
    have : ({0}ᶜ : Set ℝ) ∈ ae volume := compl_mem_ae_iff.2 (measure_singleton 0)
    exact this
  have hsub : ∀ y : ℝ, y ≠ 0 → ∫ t, |y| * F (-(t * y), y) = ∫ z, F (z, y) := by
    intro y hy
    rw [integral_const_mul]
    have := Measure.integral_comp_mul_left (fun z => F (z, y)) (-y)
    have e : ∀ t, F (-(t * y), y) = F (-y * t, y) := fun t => by ring_nf
    simp_rw [e]
    rw [this, smul_eq_mul, ← mul_assoc, abs_inv, abs_neg, mul_inv_cancel₀ (abs_ne_zero.2 hy),
      one_mul]
  have hint : Integrable H (volume.prod volume) := by
    rw [integrable_prod_iff' (by rw [← Measure.volume_eq_prod]; exact hHc.aestronglyMeasurable)]
    constructor
    · filter_upwards [hsec, hne] with y hy hy0
      have := (hy.comp_mul_left' (neg_ne_zero.2 hy0)).const_mul |y|
      refine this.congr (ae_of_all _ fun t => ?_)
      simp only [hH]
      ring_nf
    · refine hFi.integral_prod_right.congr ?_
      filter_upwards [hne] with y hy0
      rw [← hsub y hy0]
      congr 1
      funext t
      simp only [hH]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hF.logConcave.nonneg _))]
  calc ∫ t, ∫ y, |y| * F (-(t * y), y) = ∫ x, H x ∂(volume.prod volume) :=
        (integral_prod H hint).symm
    _ = ∫ y, ∫ t, H (t, y) := integral_prod_symm H hint
    _ = ∫ y, ∫ z, F (z, y) :=
        integral_congr_ae (by filter_upwards [hne] with y hy using hsub y hy)
    _ = ∫ x, F x ∂(volume.prod volume) := (integral_prod_symm F hFi).symm
    _ = 1 := by rw [← Measure.volume_eq_prod]; exact hF.integral_eq_one

/-- Log-concavity along the ray `y ↦ (-ty, y)`: `F(0) g(r) ≤ g(s) g(r - s)` for `0 < s < r`. -/
lemma ray_ineq {F : ℝ × ℝ → ℝ} (hF : IsLogConcave F) (t : ℝ) {s r : ℝ} (hs : 0 < s)
    (hsr : s < r) :
    F 0 * F (-(t * r), r) ≤ F (-(t * s), s) * F (-(t * (r - s)), r - s) := by
  have hr : 0 < r := hs.trans hsr
  set θ := s / r with hθ
  have hθr : θ * r = s := div_mul_cancel₀ s hr.ne'
  have hθ0 : 0 ≤ θ := (div_pos hs hr).le
  have hθ1 : θ ≤ 1 := (div_le_one hr).2 hsr.le
  have h1 := hF.2 0 (-(t * r), r) θ hθ0 hθ1
  have h2 := hF.2 0 (-(t * r), r) (1 - θ) (by linarith) (by linarith)
  have p1 : (1 - θ) • (0 : ℝ × ℝ) + θ • (-(t * r), r) = (-(t * s), s) := by
    simp only [smul_zero, zero_add, Prod.smul_mk, smul_eq_mul]
    rw [← hθr]
    ext <;> simp only; ring
  have p2 : (1 - (1 - θ)) • (0 : ℝ × ℝ) + (1 - θ) • (-(t * r), r) =
      (-(t * (r - s)), r - s) := by
    simp only [smul_zero, zero_add, Prod.smul_mk, smul_eq_mul]
    rw [← hθr]
    ext <;> simp only <;> ring
  rw [p1] at h1
  rw [p2, sub_sub_cancel] at h2
  have hA := hF.nonneg 0
  have hB := hF.nonneg (-(t * r), r)
  have e : (1 - θ) + θ = 1 := by ring
  have e' : θ + (1 - θ) = 1 := by ring
  calc F 0 * F (-(t * r), r)
      = (F 0 ^ (1 - θ) * F 0 ^ θ) * (F (-(t * r), r) ^ θ * F (-(t * r), r) ^ (1 - θ)) := by
        rw [← Real.rpow_add' hA (by rw [e]; norm_num), ← Real.rpow_add' hB (by rw [e']; norm_num),
          e, e', Real.rpow_one, Real.rpow_one]
    _ = (F 0 ^ (1 - θ) * F (-(t * r), r) ^ θ) * (F 0 ^ θ * F (-(t * r), r) ^ (1 - θ)) := by ring
    _ ≤ F (-(t * s), s) * F (-(t * (r - s)), r - s) :=
        mul_le_mul h1 h2 (by positivity) (hF.nonneg _)

/-- Integrating the ray inequality over the quadrant: `A ∫_0^∞ y g ≤ (∫_0^∞ g)²`. -/
lemma mul_integral_Ioi_le {g : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hg0 : ∀ y, 0 ≤ g y)
    (hgc : Continuous g) (hgi : Integrable g)
    (hray : ∀ s r, 0 < s → s < r → A * g r ≤ g s * g (r - s)) :
    A * ∫ y in Ioi 0, y * g y ≤ (∫ y in Ioi 0, g y) ^ 2 := by
  set h : ℝ → ℝ := (Ioi (0 : ℝ)).indicator g with hh_def
  have hh0 : ∀ y, 0 ≤ h y := fun y => indicator_nonneg (fun y _ => hg0 y) y
  have hh : Integrable h := hgi.indicator measurableSet_Ioi
  set L := ContinuousLinearMap.mul ℝ ℝ
  have hconv_int : Integrable (h ⋆[L] h) := hh.integrable_convolution L hh
  have hconv_eq : ∫ x, (h ⋆[L] h) x = (∫ x, h x) * ∫ x, h x := integral_convolution L hh hh
  have hconv_nonneg : ∀ x, 0 ≤ (h ⋆[L] h) x := fun x => by
    rw [convolution_mul]
    exact integral_nonneg fun s => mul_nonneg (hh0 s) (hh0 _)
  have hpt : ∀ r ∈ Ioi (0 : ℝ), A * (r * g r) ≤ (h ⋆[L] h) r := by
    intro r hr
    rw [convolution_mul]
    have e : (fun s => h s * h (r - s)) = (Ioo 0 r).indicator (fun s => g s * g (r - s)) := by
      funext s
      simp only [hh_def, indicator, mem_Ioi, mem_Ioo, sub_pos]
      split_ifs <;> simp_all
    rw [e, integral_indicator measurableSet_Ioo]
    have hcont : Continuous fun s => g s * g (r - s) := hgc.mul (hgc.comp (by fun_prop))
    have hio : IntegrableOn (fun s => g s * g (r - s)) (Ioo 0 r) :=
      (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    calc A * (r * g r) = ∫ s in Ioo 0 r, A * g r := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le (le_of_lt hr), smul_eq_mul]; ring
      _ ≤ ∫ s in Ioo 0 r, g s * g (r - s) :=
          setIntegral_mono_on (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hio
            measurableSet_Ioo
            (fun s hs => hray s r hs.1 hs.2)
  calc A * ∫ y in Ioi 0, y * g y = ∫ y in Ioi 0, A * (y * g y) := (integral_const_mul _ _).symm
    _ ≤ ∫ y in Ioi 0, (h ⋆[L] h) y :=
        integral_mono_of_nonneg
          ((ae_restrict_mem measurableSet_Ioi).mono fun y hy =>
            mul_nonneg hA (mul_nonneg (le_of_lt hy) (hg0 y)))
          hconv_int.integrableOn
          ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => hpt y hy)
    _ ≤ ∫ y, (h ⋆[L] h) y := setIntegral_le_integral hconv_int (ae_of_all _ hconv_nonneg)
    _ = (∫ y in Ioi 0, g y) ^ 2 := by
        rw [hconv_eq, hh_def, integral_indicator measurableSet_Ioi]; ring

end Det

namespace IsEvenLogConcaveDensity

variable {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F)
include hF

theorem integrable_sq_fst : Integrable fun x : ℝ × ℝ => x.1 ^ 2 * F x := by
  have hm : AEStronglyMeasurable (fun x : ℝ × ℝ => x.1 ^ 2 * F x) :=
    (continuous_fst.pow 2).aestronglyMeasurable.mul hF.integrable.aestronglyMeasurable
  rw [Measure.volume_eq_prod] at hm ⊢
  rw [integrable_prod_iff hm]
  constructor
  · refine ae_of_all _ fun z => ?_
    have := (hF.integrable_section 0 z).const_mul (z ^ 2)
    simpa using this
  · have hp := Det.integrable_sq_mul (hF.lineDensity_isLogConcave 0) (hF.lineDensity_even 0)
      (hF.integrable_lineDensity 0)
    refine hp.congr (ae_of_all _ fun z => ?_)
    simp only [lineDensity_zero]
    rw [← integral_const_mul]
    congr 1
    funext y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg z) (hF.logConcave.nonneg _))]

theorem integrable_sq_snd : Integrable fun x : ℝ × ℝ => x.2 ^ 2 * F x := by
  have h := (Det.isEvenLogConcaveDensity_swap hF).integrable_sq_fst
  rw [Measure.volume_eq_prod] at h ⊢
  exact h.swap

theorem integral_mul_lineDensity (t : ℝ) : ∫ s, s * lineDensity F t s = 0 :=
  Det.integral_eq_zero_of_odd fun z => by rw [hF.lineDensity_even]; ring

lemma _root_.BNT.Det.integrable_mul_fst_snd : Integrable fun x : ℝ × ℝ => x.1 * x.2 * F x := by
  refine Integrable.mono' (hF.integrable_sq_fst.add hF.integrable_sq_snd) ?_
    (ae_of_all _ fun x => ?_)
  · exact ((continuous_fst.mul continuous_snd).aestronglyMeasurable).mul
      hF.integrable.aestronglyMeasurable
  · have hFx := hF.logConcave.nonneg x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hFx, abs_mul]
    have : |x.1| * |x.2| ≤ x.1 ^ 2 + x.2 ^ 2 := by
      rw [← sq_abs x.1, ← sq_abs x.2]
      nlinarith [sq_nonneg (|x.1| - |x.2|), abs_nonneg x.1, abs_nonneg x.2]
    calc |x.1| * |x.2| * F x ≤ (x.1 ^ 2 + x.2 ^ 2) * F x := mul_le_mul_of_nonneg_right this hFx
      _ = x.1 ^ 2 * F x + x.2 ^ 2 * F x := by ring

/-- `Var(Z + tY) = Σ₁₁ + 2 t Σ₁₂ + t² Σ₂₂`. -/
theorem integral_sq_lineDensity (t : ℝ) :
    ∫ s, s ^ 2 * lineDensity F t s =
      planarMoment F 2 0 + 2 * t * planarMoment F 1 1 + t ^ 2 * planarMoment F 0 2 := by
  have h1 := (hF.shear' t).integrable_sq_fst
  have e1 : ∫ s, s ^ 2 * lineDensity F t s = ∫ x : ℝ × ℝ, x.1 ^ 2 * shear t F x := by
    rw [Measure.volume_eq_prod] at h1
    rw [Measure.volume_eq_prod, integral_prod _ h1]
    congr 1
    funext s
    simp only [lineDensity, shear]
    rw [integral_const_mul]
  have hG : Integrable fun w : ℝ × ℝ => (w.1 + t * w.2) ^ 2 * F w := by
    have := (hF.integrable_sq_fst.add ((Det.integrable_mul_fst_snd hF).const_mul (2 * t))).add
      (hF.integrable_sq_snd.const_mul (t ^ 2))
    refine this.congr (ae_of_all _ fun w => ?_)
    simp only [Pi.add_apply]
    ring
  have e2 : ∫ x : ℝ × ℝ, x.1 ^ 2 * shear t F x = ∫ x, (x.1 + t * x.2) ^ 2 * F x := by
    rw [← integral_comp_of_measurePreserving (measurePreserving_shearMap t) hG]
    congr 1
    funext x
    simp only [shear]
    ring_nf
  rw [e1, e2]
  have h3 : (fun x : ℝ × ℝ => (x.1 + t * x.2) ^ 2 * F x) = fun x =>
      (x.1 ^ 2 * x.2 ^ 0 * F x + 2 * t * (x.1 ^ 1 * x.2 ^ 1 * F x)) +
        t ^ 2 * (x.1 ^ 0 * x.2 ^ 2 * F x) := by
    funext x; ring
  have i1 : Integrable fun x : ℝ × ℝ => x.1 ^ 2 * x.2 ^ 0 * F x := by
    simpa using hF.integrable_sq_fst
  have i2 : Integrable fun x : ℝ × ℝ => 2 * t * (x.1 ^ 1 * x.2 ^ 1 * F x) := by
    simpa using (Det.integrable_mul_fst_snd hF).const_mul (2 * t)
  have i3 : Integrable fun x : ℝ × ℝ => t ^ 2 * (x.1 ^ 0 * x.2 ^ 2 * F x) := by
    simpa using hF.integrable_sq_snd.const_mul (t ^ 2)
  have i12 : Integrable fun x : ℝ × ℝ =>
      x.1 ^ 2 * x.2 ^ 0 * F x + 2 * t * (x.1 ^ 1 * x.2 ^ 1 * F x) := i1.add i2
  rw [h3, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]
  rfl

theorem stdDev_lineDensity (t : ℝ) :
    stdDev (lineDensity F t) =
      Real.sqrt (planarMoment F 2 0 + 2 * t * planarMoment F 1 1 + t ^ 2 * planarMoment F 0 2) := by
  rw [stdDev, hF.integral_sq_lineDensity, hF.integral_mul_lineDensity]
  simp

lemma _root_.BNT.Det.lineDensity_zero_pos (t : ℝ) : 0 < lineDensity F t 0 := by
  rcases (hF.lineDensity_nonneg t 0).eq_or_lt with h | h
  · exfalso
    have h0 : ∀ z, lineDensity F t z = 0 := fun z =>
      le_antisymm (h ▸ (hF.lineDensity_isLogConcave t).le_zero_of_even (hF.lineDensity_even t) z)
        (hF.lineDensity_nonneg t z)
    have h1 := hF.integral_lineDensity t
    simp [h0] at h1
  · exact h

/-- (5.9) applied to `p_t`, which is maximal at `0`: `Var(Z + tY) ≥ 1 / (12 p_t(0)²)`. -/
theorem integral_sq_lineDensity_ge (t : ℝ) :
    1 / (12 * lineDensity F t 0 ^ 2) ≤ ∫ s, s ^ 2 * lineDensity F t s := by
  have h2 := Det.integrable_sq_mul (hF.lineDensity_isLogConcave t) (hF.lineDensity_even t)
    (hF.integrable_lineDensity t)
  have := moment_ge_of_le 0 (Det.lineDensity_zero_pos hF t) (hF.lineDensity_nonneg t)
    (fun y => (hF.lineDensity_isLogConcave t).le_zero_of_even (hF.lineDensity_even t) y)
    (hF.integrable_lineDensity t) (by simpa using h2)
  rw [hF.integral_lineDensity t] at this
  simpa using this

theorem lineDensity_zero_pos (t : ℝ) : 0 < lineDensity F t 0 :=
  Det.lineDensity_zero_pos hF t

lemma _root_.BNT.Det.quad_pos (t : ℝ) :
    0 < planarMoment F 2 0 + 2 * t * planarMoment F 1 1 + t ^ 2 * planarMoment F 0 2 := by
  rw [← hF.integral_sq_lineDensity]
  refine lt_of_lt_of_le ?_ (hF.integral_sq_lineDensity_ge t)
  have := hF.lineDensity_zero_pos t
  positivity

theorem planarMoment_two_zero_pos : 0 < planarMoment F 2 0 := by
  simpa using Det.quad_pos hF 0

theorem planarMoment_zero_two_pos : 0 < planarMoment F 0 2 := by
  have h := (Det.isEvenLogConcaveDensity_swap hF).planarMoment_two_zero_pos
  have e : planarMoment (fun x => F x.swap) 2 0 = planarMoment F 0 2 := by
    simp only [planarMoment]
    rw [Measure.volume_eq_prod,
      ← integral_prod_swap (fun x : ℝ × ℝ => x.1 ^ 0 * x.2 ^ 2 * F x)]
    congr 1
    funext x
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  rwa [e] at h

/-- The covariance matrix is positive definite. -/
theorem det_pos : 0 < planarMoment F 2 0 * planarMoment F 0 2 - planarMoment F 1 1 ^ 2 := by
  have hc := hF.planarMoment_zero_two_pos
  have h := Det.quad_pos hF (-planarMoment F 1 1 / planarMoment F 0 2)
  have e : planarMoment F 2 0 + 2 * (-planarMoment F 1 1 / planarMoment F 0 2) *
      planarMoment F 1 1 + (-planarMoment F 1 1 / planarMoment F 0 2) ^ 2 * planarMoment F 0 2 =
      (planarMoment F 2 0 * planarMoment F 0 2 - planarMoment F 1 1 ^ 2) / planarMoment F 0 2 := by
    field_simp
    ring
  rw [e] at h
  exact (div_pos_iff_of_pos_right hc).1 h

end IsEvenLogConcaveDensity

/-- For each slope `t`: `F(0) ∫ |y| F(-ty, y) dy ≤ p_t(0)² / 2` (ray inequality integrated over
the quadrant, and evenness of the line section `y ↦ F(-ty, y)`). -/
lemma Det.ray_bound {F : ℝ × ℝ → ℝ} (hF : IsEvenLogConcaveDensity F) (hc : Continuous F)
    (t : ℝ) : F 0 * ∫ y, |y| * F (-(t * y), y) ≤ lineDensity F t 0 ^ 2 / 2 := by
  set g : ℝ → ℝ := fun y => F (-(t * y), y) with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y => hF.logConcave.nonneg _
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hgi : Integrable g := by
    refine (hF.integrable_section t 0).congr (ae_of_all _ fun y => ?_)
    simp only [hg, zero_sub]
  have hgeven : ∀ y, g |y| = g y := by
    intro y
    rcases abs_choice y with h | h <;> rw [h]
    simp only [hg]
    rw [← hF.even]
    congr 1
    ext <;> simp
  have hp : lineDensity F t 0 = 2 * ∫ y in Ioi 0, g y := by
    rw [← integral_comp_abs]
    simp only [lineDensity, zero_sub]
    congr 1
    funext y
    rw [hgeven]
  have hJ : ∫ y, |y| * F (-(t * y), y) = 2 * ∫ y in Ioi 0, y * g y := by
    rw [← integral_comp_abs (f := fun y => y * g y)]
    congr 1
    funext y
    rw [hgeven]
  have key := Det.mul_integral_Ioi_le (hF.logConcave.nonneg 0) hg0 hgc hgi
    (fun s r hs hsr => Det.ray_ineq hF.logConcave t hs hsr)
  rw [hJ, hp]
  nlinarith [key]

/-- **Lemma 5.2** (the determinant bound), in unnormalized form: `F(0) √(det Σ) ≤ π / 4`. -/
theorem IsRegular.det_bound {F : ℝ × ℝ → ℝ} (hF : IsRegular F) :
    F 0 * Real.sqrt (planarMoment F 2 0 * planarMoment F 0 2 - planarMoment F 1 1 ^ 2) ≤
      π / 4 := by
  have hE := hF.isEvenLogConcaveDensity
  have hc : Continuous F := by
    have := (hF.isNiceDensity_shear 0).continuous
    convert this using 1
    funext x
    simp [shear]
  have hD := hE.det_pos
  obtain ⟨hVi, hVI⟩ := Det.integral_inv_quadratic hE.planarMoment_zero_two_pos hD
  set a := planarMoment F 2 0
  set b := planarMoment F 1 1
  set c := planarMoment F 0 2
  have hpt : ∀ t, F 0 * ∫ y, |y| * F (-(t * y), y) ≤
      (4 : ℝ)⁻¹ * (a + 2 * t * b + t ^ 2 * c)⁻¹ := by
    intro t
    have h1 := Det.ray_bound hE hc t
    have hV := Det.quad_pos hE t
    have h2 := sq_mul_moment_le (hE.lineDensity_isLogConcave t) (hE.lineDensity_even t)
      (hE.integrable_lineDensity t) (hE.integral_lineDensity t)
    rw [hE.integral_sq_lineDensity] at h2
    refine h1.trans ?_
    rw [← one_div, ← one_div, div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
    nlinarith [h2]
  have hF0 : 0 ≤ F 0 := hE.logConcave.nonneg 0
  have hr : 0 < Real.sqrt (a * c - b ^ 2) := Real.sqrt_pos.2 hD
  have hmain : F 0 ≤ (4 : ℝ)⁻¹ * (π / Real.sqrt (a * c - b ^ 2)) := by
    calc F 0 = F 0 * ∫ t, ∫ y, |y| * F (-(t * y), y) := by
          rw [Det.integral_abs_mul_ray hE hc, mul_one]
      _ = ∫ t, F 0 * ∫ y, |y| * F (-(t * y), y) := (integral_const_mul _ _).symm
      _ ≤ ∫ t, (4 : ℝ)⁻¹ * (a + 2 * t * b + t ^ 2 * c)⁻¹ :=
          integral_mono_of_nonneg
            (ae_of_all _ fun t => mul_nonneg hF0
              (integral_nonneg fun y => mul_nonneg (abs_nonneg y) (hE.logConcave.nonneg _)))
            (hVi.const_mul _) (ae_of_all _ hpt)
      _ = (4 : ℝ)⁻¹ * (π / Real.sqrt (a * c - b ^ 2)) := by rw [integral_const_mul, hVI]
  calc F 0 * Real.sqrt (a * c - b ^ 2)
      ≤ (4 : ℝ)⁻¹ * (π / Real.sqrt (a * c - b ^ 2)) * Real.sqrt (a * c - b ^ 2) :=
        mul_le_mul_of_nonneg_right hmain hr.le
    _ = π / 4 := by field_simp

end BNT
