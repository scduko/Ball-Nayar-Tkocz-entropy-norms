/-
# Chord bodies: the change of variables to the upper endpoint

For a chord body with global data, integrals over the line of functions of the density of
`Z + t Y` are rewritten as integrals over `[-R, R]` in the parametrization of the sheared chords by
the abscissa `x` of the preimage of their upper endpoint: `dz = (1 + t a(x)) dx`. The central
symmetry of the body gives an identity exchanging the slopes of the upper and lower boundaries.
-/
import BNT.Planar.ChordVariation.Basic

open MeasureTheory Real Set Filter Topology

namespace BNT

namespace ChordVar

variable {R Λ : ℝ} {a g : ℝ → ℝ} {t : ℝ}

namespace Setup

/-- The change of variables `z = Z_t(x)`, `dz = (1 + t a(x)) dx`. -/
lemma integral_comp_Zmap (h : Setup R Λ a g) (ht : |t| * Λ < 1) (ψ : ℝ → ℝ) :
    ∫ z, ψ z = ∫ x, (1 + t * a x) * ψ (Zmap g t x) := by
  set s : Set ℝ := {x | ContinuousAt a x} with hs_def
  have hsc : sᶜ.Countable := h.anti.countable_not_continuousAt
  have hs : MeasurableSet s := hsc.measurableSet.of_compl
  have hd : ∀ x ∈ s, HasDerivWithinAt (Zmap g t) (1 + t * a x) s x := fun x hx =>
    ((hasDerivAt_id x).add ((h.hasDerivAt_g hx).const_mul t)).hasDerivWithinAt
  have hinj : InjOn (Zmap g t) s := (h.strictMono_Zmap ht).injective.injOn
  have key := integral_image_eq_integral_abs_deriv_smul hs hd hinj ψ
  have h1 : ∀ᵐ x, x ∈ s := by
    filter_upwards [hsc.ae_notMem volume] with x hx
    exact not_not.1 hx
  have h2 : ∀ᵐ z, z ∈ Zmap g t '' s := by
    have h3 : (Zmap g t '' s)ᶜ ⊆ Zmap g t '' sᶜ := by
      intro z hz
      obtain ⟨x, rfl⟩ := h.surjective_Zmap ht z
      exact ⟨x, fun hx => hz ⟨x, hx, rfl⟩, rfl⟩
    filter_upwards [((hsc.image _).mono h3).ae_notMem volume] with z hz
    exact not_not.1 hz
  rw [Measure.restrict_eq_self_of_ae_mem h2, Measure.restrict_eq_self_of_ae_mem h1] at key
  rw [key]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, abs_of_pos (h.one_add_pos ht x)]

/-- Integrals over the line of functions of the chord length vanishing on degenerate chords are
integrals over `[-R, R]`. -/
lemma integral_ite_Dfun (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) (w Φ : ℝ → ℝ) :
    ∫ x, w x * (if 0 < Dfun g t x then Φ (Dfun g t x) else 0) =
      ∫ x in (-R)..R, w x * Φ (Dfun g t x) := by
  have h1 : (fun x => w x * (if 0 < Dfun g t x then Φ (Dfun g t x) else 0)) =
      (Ioo (-R) R).indicator fun x => w x * Φ (Dfun g t x) := by
    funext x
    by_cases hx : x ∈ Ioo (-R) R
    · rw [indicator_of_mem hx, ite_eq_left ((h.Dfun_pos_iff ht).2 (abs_lt.2 hx))]
    · rw [indicator_of_notMem hx, ite_eq_right (fun hD => hx (abs_lt.1 ((h.Dfun_pos_iff ht).1 hD))),
        mul_zero]
  rw [h1, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by linarith [h.R_pos])]

/-- Integrals of functions of the density of `Z + t Y`, in the parametrization of the chords by
their upper endpoints. -/
lemma integral_lineDensity (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) {K : Set (ℝ × ℝ)}
    (hK : K = chordSet R g) {Ψ : ℝ → ℝ} (hΨ : Ψ 0 = 0) :
    ∫ z, Ψ (lineDensity (uniformDensity K) t z) =
      ∫ x in (-R)..R, (1 + t * a x) * Ψ ((volume K).toReal⁻¹ * Dfun g t x) := by
  have ht1 : |t| * Λ < 1 := lt_of_le_of_lt ht (by norm_num)
  rw [h.integral_comp_Zmap ht1,
    ← h.integral_ite_Dfun ht (fun x => 1 + t * a x) fun u => Ψ ((volume K).toReal⁻¹ * u)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [h.lineDensity_eq ht1 hK, h.Zinv_Zmap ht1]
  change _ * Ψ (_ * max (Dfun g t x) 0) = _
  by_cases hD : 0 < Dfun g t x
  · rw [ite_eq_left hD, max_eq_left hD.le]
  · rw [ite_eq_right hD, max_eq_right (not_lt.1 hD), mul_zero, hΨ]

/-- The symmetry identity on the line: reflecting `z ↦ -z` exchanges the upper and the lower
endpoints of the sheared chords. -/
lemma integral_symm_aux (h : Setup R Λ a g) (ht : |t| * Λ < 1) (Θ : ℝ → ℝ) :
    ∫ x, (1 + t * a x) * (a (sig g t x) / (1 + t * a (sig g t x)) * Θ (Dfun g t x)) =
      ∫ x, a x * Θ (Dfun g t x) := by
  set ψ : ℝ → ℝ := fun z => a (Zinv g t (-z)) / (1 + t * a (Zinv g t (-z))) *
    Θ (g (Zinv g t z) + g (Zinv g t (-z))) with hψ
  have h1 : ∫ x, (1 + t * a x) * (a (sig g t x) / (1 + t * a (sig g t x)) * Θ (Dfun g t x)) =
      ∫ z, ψ z := by
    rw [h.integral_comp_Zmap ht ψ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hψ, h.Zinv_Zmap ht, sig, Dfun]
  have h2 : ∫ z, ψ z = ∫ z, ψ (-z) := (integral_neg_eq_self ψ volume).symm
  rw [h1, h2, h.integral_comp_Zmap ht fun z => ψ (-z)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h3 := (h.one_add_pos ht x).ne'
  simp only [hψ, neg_neg, h.Zinv_Zmap ht, Dfun, sig]
  rw [add_comm (g (Zinv g t (-Zmap g t x)))]
  field_simp

/-- **The symmetry identity.** For every function `Φ` of the chord length, the slope of the
lower boundary at the lower endpoint may be replaced by the slope of the upper boundary at the
upper endpoint. -/
lemma integral_symm (h : Setup R Λ a g) (ht : |t| * Λ ≤ 1 / 4) (Φ : ℝ → ℝ) :
    ∫ x in (-R)..R,
        (1 + t * a x) * (a (sig g t x) / (1 + t * a (sig g t x))) * Φ (Dfun g t x) =
      ∫ x in (-R)..R, a x * Φ (Dfun g t x) := by
  have ht1 : |t| * Λ < 1 := lt_of_le_of_lt ht (by norm_num)
  rw [← h.integral_ite_Dfun ht (fun x => (1 + t * a x) * (a (sig g t x) / (1 + t * a (sig g t x)))),
    ← h.integral_ite_Dfun ht a, ← h.integral_symm_aux ht1 fun u => if 0 < u then Φ u else 0]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  ring

end Setup

end ChordVar

end BNT
