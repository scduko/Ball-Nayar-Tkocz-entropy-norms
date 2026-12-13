/-
# Marginals of planar densities

If `(Z, Y)` has density `G` on `ℝ²`, then `Z`, `Y` and `Z + Y` have densities
`z ↦ ∫ G(z, y) dy`, `y ↦ ∫ G(z, y) dz` and `s ↦ ∫ G(s - y, y) dy`. We state these as identities
between images of measures with densities.
-/
import BNT.Marginal

open MeasureTheory Real Set
open scoped ENNReal

namespace BNT.HigherDim

section Lintegral

variable {G : ℝ × ℝ → ℝ≥0∞}

lemma map_fst_withDensity (hG : Measurable G) :
    (volume.withDensity G).map Prod.fst = volume.withDensity fun z => ∫⁻ y, G (z, y) := by
  ext S hS
  rw [Measure.map_apply measurable_fst hS, withDensity_apply _ (measurable_fst hS),
    withDensity_apply _ hS, ← lintegral_indicator (measurable_fst hS), ← lintegral_indicator hS,
    Measure.volume_eq_prod, lintegral_prod _ (hG.indicator (measurable_fst hS)).aemeasurable]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
    exact lintegral_congr fun y => indicator_of_mem (show (z, y) ∈ Prod.fst ⁻¹' S from hz) _
  · rw [indicator_of_notMem hz]
    exact (lintegral_congr fun y =>
      indicator_of_notMem (show (z, y) ∉ Prod.fst ⁻¹' S from hz) _).trans lintegral_zero

lemma map_snd_withDensity (hG : Measurable G) :
    (volume.withDensity G).map Prod.snd = volume.withDensity fun y => ∫⁻ z, G (z, y) := by
  ext S hS
  rw [Measure.map_apply measurable_snd hS, withDensity_apply _ (measurable_snd hS),
    withDensity_apply _ hS, ← lintegral_indicator (measurable_snd hS), ← lintegral_indicator hS,
    Measure.volume_eq_prod, lintegral_prod_symm _ (hG.indicator (measurable_snd hS)).aemeasurable]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]
    exact lintegral_congr fun z => indicator_of_mem (show (z, y) ∈ Prod.snd ⁻¹' S from hy) _
  · rw [indicator_of_notMem hy]
    exact (lintegral_congr fun z =>
      indicator_of_notMem (show (z, y) ∉ Prod.snd ⁻¹' S from hy) _).trans lintegral_zero

lemma map_add_withDensity (hG : Measurable G) :
    (volume.withDensity G).map (fun x : ℝ × ℝ => x.1 + x.2) =
      volume.withDensity fun s => ∫⁻ y, G (s - y, y) := by
  have hm : Measurable fun x : ℝ × ℝ => x.1 + x.2 := measurable_fst.add measurable_snd
  ext S hS
  rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
    ← lintegral_indicator (hm hS), ← lintegral_indicator hS, Measure.volume_eq_prod,
    lintegral_prod_symm _ (hG.indicator (hm hS)).aemeasurable]
  have h1 : ∀ y, ∫⁻ z, ((fun x : ℝ × ℝ => x.1 + x.2) ⁻¹' S).indicator G (z, y) =
      ∫⁻ s, S.indicator (fun s => G (s - y, y)) s := by
    intro y
    rw [← lintegral_add_right_eq_self (fun s => S.indicator (fun s => G (s - y, y)) s) y]
    refine lintegral_congr fun z => ?_
    show _ = S.indicator (fun s => G (s - y, y)) (z + y)
    by_cases h : z + y ∈ S
    · have h' : (z, y) ∈ (fun x : ℝ × ℝ => x.1 + x.2) ⁻¹' S := h
      rw [indicator_of_mem h, indicator_of_mem h', add_sub_cancel_right]
    · have h' : (z, y) ∉ (fun x : ℝ × ℝ => x.1 + x.2) ⁻¹' S := h
      rw [indicator_of_notMem h, indicator_of_notMem h']
  simp_rw [h1]
  have hmeas : Measurable (Function.uncurry fun y s => S.indicator (fun s => G (s - y, y)) s) := by
    have e : (Function.uncurry fun y s => S.indicator (fun s => G (s - y, y)) s) =
        (Prod.snd ⁻¹' S).indicator (fun p : ℝ × ℝ => G (p.2 - p.1, p.1)) := by
      funext p
      show S.indicator (fun s => G (s - p.1, p.1)) p.2 = _
      by_cases h : p.2 ∈ S
      · rw [indicator_of_mem h, indicator_of_mem (show p ∈ Prod.snd ⁻¹' S from h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ Prod.snd ⁻¹' S from h)]
    rw [e]
    exact (hG.comp ((measurable_snd.sub measurable_fst).prodMk measurable_fst)).indicator
      (measurable_snd hS)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ S
  · simp only [indicator_of_mem hs]
  · simp only [indicator_of_notMem hs, lintegral_zero]

end Lintegral

section Real

variable {F : ℝ × ℝ → ℝ}

/-- The density `(z, y) ↦ F (y, z)` of `(Y, Z)`. -/
lemma isEvenLogConcaveDensity_swap (hF : IsEvenLogConcaveDensity F) :
    IsEvenLogConcaveDensity fun x => F x.swap := by
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  refine ⟨?_, hmp.integrable_comp_of_integrable hF.integrable, ?_, ?_⟩
  · have := hF.logConcave.comp_linearMap ((LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ))
    convert this using 1
    funext x
    rfl
  · rw [← hF.integral_eq_one]
    exact integral_comp_of_measurePreserving hmp hF.integrable
  · intro x
    rw [Prod.swap_neg, hF.even]

lemma integrable_section_fst (hF : IsEvenLogConcaveDensity F) (z : ℝ) :
    Integrable fun y => F (z, y) := by
  simpa using hF.integrable_section 0 z

lemma integrable_section_snd (hF : IsEvenLogConcaveDensity F) (y : ℝ) :
    Integrable fun z => F (z, y) := by
  simpa using (isEvenLogConcaveDensity_swap hF).integrable_section 0 y

lemma integrable_section_add (hF : IsEvenLogConcaveDensity F) (s : ℝ) :
    Integrable fun y => F (s - y, y) := by
  simpa using hF.integrable_section 1 s

variable (hF : IsEvenLogConcaveDensity F) (hFm : Measurable F)
include hF hFm

/-- `Z` has density `z ↦ ∫ F(z, y) dy`. -/
lemma map_fst_withDensity_ofReal :
    (volume.withDensity fun x => ENNReal.ofReal (F x)).map Prod.fst =
      volume.withDensity fun z => ENNReal.ofReal (∫ y, F (z, y)) := by
  rw [map_fst_withDensity hFm.ennreal_ofReal]
  congr 1
  funext z
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_section_fst hF z)
    (ae_of_all _ fun y => hF.logConcave.nonneg _)]

/-- `Y` has density `y ↦ ∫ F(z, y) dz`. -/
lemma map_snd_withDensity_ofReal :
    (volume.withDensity fun x => ENNReal.ofReal (F x)).map Prod.snd =
      volume.withDensity fun y => ENNReal.ofReal (∫ z, F (z, y)) := by
  rw [map_snd_withDensity hFm.ennreal_ofReal]
  congr 1
  funext y
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_section_snd hF y)
    (ae_of_all _ fun z => hF.logConcave.nonneg _)]

/-- `Z + Y` has density `s ↦ ∫ F(s - y, y) dy`. -/
lemma map_add_withDensity_ofReal :
    (volume.withDensity fun x => ENNReal.ofReal (F x)).map (fun x : ℝ × ℝ => x.1 + x.2) =
      volume.withDensity fun s => ENNReal.ofReal (∫ y, F (s - y, y)) := by
  rw [map_add_withDensity hFm.ennreal_ofReal]
  congr 1
  funext s
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_section_add hF s)
    (ae_of_all _ fun y => hF.logConcave.nonneg _)]

omit hF in
lemma measurable_marginal_fst : Measurable fun z => ∫ y, F (z, y) :=
  hFm.stronglyMeasurable.integral_prod_right'.measurable

omit hF in
lemma measurable_marginal_snd : Measurable fun y => ∫ z, F (z, y) :=
  hFm.stronglyMeasurable.integral_prod_left'.measurable

omit hF in
lemma measurable_marginal_add : Measurable fun s => ∫ y, F (s - y, y) := by
  have h : Measurable fun p : ℝ × ℝ => F (p.1 - p.2, p.2) :=
    hFm.comp ((measurable_fst.sub measurable_snd).prodMk measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

omit hFm in
lemma marginal_fst_nonneg (z : ℝ) : 0 ≤ ∫ y, F (z, y) :=
  integral_nonneg fun _ => hF.logConcave.nonneg _

omit hFm in
lemma marginal_snd_nonneg (y : ℝ) : 0 ≤ ∫ z, F (z, y) :=
  integral_nonneg fun _ => hF.logConcave.nonneg _

omit hFm in
lemma marginal_add_nonneg (s : ℝ) : 0 ≤ ∫ y, F (s - y, y) :=
  integral_nonneg fun _ => hF.logConcave.nonneg _

end Real

end BNT.HigherDim
