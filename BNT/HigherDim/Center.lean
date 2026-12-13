/-
# Laws symmetric about an arbitrary center

The paper assumes central symmetry about some point and translates the law to its center. The
main statements of `BNT/HigherDim.lean` are for densities that are even, i.e. centered at the
origin. Here we record the reduction: translating a density changes none of `N_{q,X}`,
`N_{∞,X}`, `σ_X` (`IsEvenLogConcaveDensityOn.translate_eq`,
`IsSymmLogConcaveDensityOn.eq_centered`), and consequently Theorem 1.1 holds verbatim for a
log-concave density symmetric about any point `a` (`IsSymmLogConcaveDensityOn`).
-/
import BNT.HigherDim

open MeasureTheory Real Set
open scoped InnerProductSpace ENNReal

namespace BNT

namespace HigherDim

/-- An even log-concave probability density on the line has finite first and second moments. -/
theorem IsEvenDensity.integrable_moments {p : ℝ → ℝ} (hp : IsEvenDensity p) :
    Integrable (fun z => z * p z) ∧ Integrable (fun z => z ^ 2 * p z) := by
  have h₂ := Det.integrable_sq_mul hp.logConcave hp.even hp.integrable
  refine ⟨Integrable.mono' (hp.integrable.add h₂)
    (measurable_id.mul hp.measurable).aestronglyMeasurable ?_, h₂⟩
  refine ae_of_all _ fun z => ?_
  change ‖z * p z‖ ≤ p z + z ^ 2 * p z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg z)]
  have h : |z| ≤ 1 + z ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (z - 1), sq_nonneg (z + 1)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h (hp.nonneg z)

/-- Translating a density on the line changes neither `N_q` nor `N_∞`. -/
theorem entropyPow_translate (p : ℝ → ℝ) (hp : Measurable p) (q b : ℝ) :
    entropyPow q (fun x => p (x + b)) = entropyPow q p ∧
      entropyPowTop (fun x => p (x + b)) = entropyPowTop p := by
  constructor
  · unfold entropyPow
    split_ifs
    · rw [integral_add_right_eq_self (fun x => Real.negMulLog (p x)) b]
    · rw [integral_add_right_eq_self (fun x => p x ^ q) b]
  · have h := eLpNorm_map_measure (μ := (volume : Measure ℝ)) (p := ⊤)
      hp.aestronglyMeasurable (measurable_id.add_const b).aemeasurable
    have hmp : MeasurePreserving (fun x : ℝ => x + b) volume volume :=
      measurePreserving_add_right volume b
    change eLpNorm p ⊤ (Measure.map (fun x : ℝ => x + b) volume) =
      eLpNorm (fun x => p (x + b)) ⊤ volume at h
    rw [hmp.map_eq] at h
    unfold entropyPowTop
    rw [h]

/-- Translating an even log-concave density on the line does not change its standard
deviation. -/
theorem IsEvenDensity.stdDev_translate {p : ℝ → ℝ} (hp : IsEvenDensity p) (b : ℝ) :
    stdDev (fun x => p (x + b)) = stdDev p := by
  obtain ⟨h₁, h₂⟩ := hp.integrable_moments
  have hfirst : (∫ x, x * p (x + b)) = (∫ x, x * p x) - b := by
    calc
      _ = ∫ x, (x - b) * p x := by
        simpa only [add_sub_cancel_right] using
          integral_add_right_eq_self (fun x => (x - b) * p x) b (μ := volume)
      _ = _ := by
        simp_rw [sub_mul]
        rw [integral_sub h₁ (hp.integrable.const_mul b), integral_const_mul, hp.integral_eq_one,
          mul_one]
  have hsecond : (∫ x, x ^ 2 * p (x + b)) =
      (∫ x, x ^ 2 * p x) - 2 * b * (∫ x, x * p x) + b ^ 2 := by
    calc
      _ = ∫ x, (x - b) ^ 2 * p x := by
        simpa only [add_sub_cancel_right] using
          integral_add_right_eq_self (fun x => (x - b) ^ 2 * p x) b (μ := volume)
      _ = ∫ x, (x ^ 2 * p x - 2 * b * (x * p x)) + b ^ 2 * p x := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by ring
      _ = _ := by
        have hh : Integrable (fun x => x ^ 2 * p x - 2 * b * (x * p x)) :=
          h₂.sub (h₁.const_mul (2 * b))
        rw [integral_add hh (hp.integrable.const_mul (b ^ 2)),
          integral_sub h₂ (h₁.const_mul (2 * b)), integral_const_mul, integral_const_mul,
          hp.integral_eq_one, mul_one]
  unfold stdDev
  rw [hfirst, hsecond]
  congr 1
  ring

end HigherDim

open HigherDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The law with density `x ↦ f (x - a)` is the translate by `a` of the law with density `f`. -/
theorem lawOf_translate (f : E → ℝ) (a : E) :
    lawOf (fun x => f (x + -a)) = (lawOf f).map (fun x => x + a) := by
  ext S hS
  have h : Measurable (fun x : E => x + a) := measurable_id.add_const a
  rw [Measure.map_apply h hS, lawOf, lawOf, withDensity_apply _ hS,
    withDensity_apply _ (h hS), ← lintegral_indicator hS, ← lintegral_indicator (h hS)]
  rw [← lintegral_add_right_eq_self (S.indicator (fun x => ENNReal.ofReal (f (x + -a)))) a]
  apply lintegral_congr
  intro x
  simp [Set.indicator, add_assoc]
  rfl

/-- Translating an even log-concave law by `a` changes none of `N_{q,X}(v)`, `N_{∞,X}(v)`,
`σ_X(v)`, for every direction `v`, including `v = 0`. -/
theorem IsEvenLogConcaveDensityOn.translate_eq {f : E → ℝ} (hf : IsEvenLogConcaveDensityOn f)
    (a : E) (q : ℝ) (v : E) :
    entropyNorm q (fun x => f (x - a)) v = entropyNorm q f v ∧
      entropyNormTop (fun x => f (x - a)) v = entropyNormTop f v ∧
      stdDevNorm (fun x => f (x - a)) v = stdDevNorm f v := by
  set g := fun x => f (x - a) with hgdef
  by_cases hv : v = 0
  · simp [hv, entropyNorm, entropyNormTop, stdDevNorm]
  obtain ⟨p, hp, hl⟩ := hf.exists_law_inner hv
  let b := ⟪v, a⟫_ℝ
  let r := fun s => p (s + -b)
  have hg : lawOf g = (lawOf f).map (fun x => x + a) := by
    simpa only [g, sub_eq_add_neg] using lawOf_translate f a
  have hl' : (lawOf g).map (fun x => ⟪v, x⟫_ℝ) = lawOf r := by
    have ha : Measurable (fun x : E => x + a) := measurable_id.add_const a
    have hb : Measurable (fun y : ℝ => y + b) := measurable_id.add_const b
    rw [hg, Measure.map_map (measurable_inner_left v) ha]
    change _ = lawOf (fun s => p (s + -b))
    rw [lawOf_translate, show lawOf p = (lawOf f).map (fun x => ⟪v, x⟫_ℝ) from hl.symm,
      Measure.map_map hb (measurable_inner_left v)]
    congr 1
    funext x
    simp only [Function.comp_apply, inner_add_right, b]
  have hrm : Measurable r := hp.measurable.comp (measurable_id.add_const (-b))
  have hr : ∀ x, 0 ≤ r x := fun x => hp.nonneg _
  have hgm : Measurable g := hf.measurable.comp (measurable_id.sub_const a)
  have hg0 : ∀ x, 0 ≤ g x := fun x => hf.nonneg _
  change (lawOf g).map (fun x => ⟪v, x⟫_ℝ) =
    volume.withDensity (fun s => ENNReal.ofReal (r s)) at hl'
  rw [entropyNorm_eq_of_law hv hrm hr hl', entropyNorm_eq_of_law hv hp.measurable hp.nonneg hl,
    entropyNormTop_eq_of_law hv hrm hr hl',
    entropyNormTop_eq_of_law hv hp.measurable hp.nonneg hl,
    stdDevNorm_eq_of_law hgm hg0 hrm hr hl',
    stdDevNorm_eq_of_law hf.measurable hf.nonneg hp.measurable hp.nonneg hl]
  exact ⟨(entropyPow_translate p hp.measurable q (-b)).1,
    (entropyPow_translate p hp.measurable q (-b)).2, hp.stdDev_translate (-b)⟩

/-- A log-concave probability density on `E` that is symmetric about the point `a`. -/
structure IsSymmLogConcaveDensityOn (g : E → ℝ) (a : E) : Prop where
  measurable : Measurable g
  logConcave : IsLogConcave g
  integrable : Integrable g
  integral_eq_one : ∫ x, g x = 1
  symm : ∀ x, g (a - x) = g (a + x)

namespace IsSymmLogConcaveDensityOn

variable {g : E → ℝ} {a : E}

/-- An even log-concave density is symmetric about the origin. -/
theorem of_even {f : E → ℝ} (hf : IsEvenLogConcaveDensityOn f) :
    IsSymmLogConcaveDensityOn f 0 :=
  ⟨hf.measurable, hf.logConcave, hf.integrable, hf.integral_eq_one, fun x => by
    simpa using hf.even x⟩

variable (hg : IsSymmLogConcaveDensityOn g a)
include hg

/-- Translating the center to the origin gives an even log-concave density. -/
theorem centered : IsEvenLogConcaveDensityOn (fun x => g (x + a)) := by
  refine ⟨hg.measurable.comp (measurable_id.add_const a), ⟨fun x => hg.logConcave.1 _, ?_⟩,
    hg.integrable.comp_add_right a, ?_, fun x => ?_⟩
  · intro x y θ h0 h1
    have h := hg.logConcave.2 (x + a) (y + a) θ h0 h1
    have e : (1 - θ) • (x + a) + θ • (y + a) = (1 - θ) • x + θ • y + a := by
      rw [smul_add, smul_add]
      have : (1 - θ) • a + θ • a = a := by rw [← add_smul]; simp
      calc (1 - θ) • x + (1 - θ) • a + (θ • y + θ • a)
          = (1 - θ) • x + θ • y + ((1 - θ) • a + θ • a) := by abel
        _ = _ := by rw [this]
    rwa [e] at h
  · rw [integral_add_right_eq_self (fun x => g x) a, hg.integral_eq_one]
  · have h := hg.symm x
    rw [show -x + a = a - x by abel, h, add_comm]

/-- The entropy norms and the standard deviation of a law symmetric about `a` are those of the
law translated to the origin. -/
theorem eq_centered (q : ℝ) (v : E) :
    entropyNorm q g v = entropyNorm q (fun x => g (x + a)) v ∧
      entropyNormTop g v = entropyNormTop (fun x => g (x + a)) v ∧
      stdDevNorm g v = stdDevNorm (fun x => g (x + a)) v := by
  have h := hg.centered.translate_eq a q v
  have e : (fun x => (fun x => g (x + a)) (x - a)) = g := by
    funext x
    simp
  rwa [e] at h

/-! ### Theorem 1.1 for a law symmetric about an arbitrary center -/

theorem entropyNorm_pos {q : ℝ} (hq : 0 < q) {v : E} (hv : v ≠ 0) : 0 < entropyNorm q g v := by
  rw [(hg.eq_centered q v).1]
  exact hg.centered.entropyNorm_pos hq hv

theorem entropyNorm_smul {q : ℝ} (hq : 0 < q) (c : ℝ) (v : E) :
    entropyNorm q g (c • v) = |c| * entropyNorm q g v := by
  rw [(hg.eq_centered q v).1, (hg.eq_centered q (c • v)).1]
  exact hg.centered.entropyNorm_smul hq c v

theorem entropyNorm_add_le {q : ℝ} (hq : 0 < q) (u v : E) :
    entropyNorm q g (u + v) ≤ entropyNorm q g u + entropyNorm q g v := by
  rw [(hg.eq_centered q u).1, (hg.eq_centered q v).1, (hg.eq_centered q (u + v)).1]
  exact hg.centered.entropyNorm_add_le hq u v

theorem entropyNorm_deficit {q : ℝ} (hq : 0 < q) (u v : E) :
    deficitConst q * (stdDevNorm g u + stdDevNorm g v - stdDevNorm g (u + v)) ≤
      entropyNorm q g u + entropyNorm q g v - entropyNorm q g (u + v) := by
  rw [(hg.eq_centered q u).1, (hg.eq_centered q v).1, (hg.eq_centered q (u + v)).1,
    (hg.eq_centered q u).2.2, (hg.eq_centered q v).2.2, (hg.eq_centered q (u + v)).2.2]
  exact hg.centered.entropyNorm_deficit hq u v

theorem entropyNorm_add_eq_iff {q : ℝ} (hq : 0 < q) (u v : E) :
    entropyNorm q g (u + v) = entropyNorm q g u + entropyNorm q g v ↔
      u = 0 ∨ v = 0 ∨ ∃ c : ℝ, 0 < c ∧ v = c • u := by
  rw [(hg.eq_centered q u).1, (hg.eq_centered q v).1, (hg.eq_centered q (u + v)).1]
  exact hg.centered.entropyNorm_add_eq_iff hq u v

theorem strictConvex_entropyNorm_ball {q : ℝ} (hq : 0 < q) :
    StrictConvex ℝ {v : E | entropyNorm q g v ≤ 1} := by
  have e : {v : E | entropyNorm q g v ≤ 1} =
      {v : E | entropyNorm q (fun x => g (x + a)) v ≤ 1} := by
    ext v
    simp only [mem_ofPred_eq, (hg.eq_centered q v).1]
  rw [e]
  exact hg.centered.strictConvex_entropyNorm_ball hq

theorem entropyNormTop_pos {v : E} (hv : v ≠ 0) : 0 < entropyNormTop g v := by
  rw [(hg.eq_centered 1 v).2.1]
  exact hg.centered.entropyNormTop_pos hv

theorem entropyNormTop_smul (c : ℝ) (v : E) :
    entropyNormTop g (c • v) = |c| * entropyNormTop g v := by
  rw [(hg.eq_centered 1 v).2.1, (hg.eq_centered 1 (c • v)).2.1]
  exact hg.centered.entropyNormTop_smul c v

theorem entropyNormTop_add_le (u v : E) :
    entropyNormTop g (u + v) ≤ entropyNormTop g u + entropyNormTop g v := by
  rw [(hg.eq_centered 1 u).2.1, (hg.eq_centered 1 v).2.1, (hg.eq_centered 1 (u + v)).2.1]
  exact hg.centered.entropyNormTop_add_le u v

end IsSymmLogConcaveDensityOn

end BNT
