/-
# Comparison with the square: the superlevel length

For a nonincreasing `ℓ` on `[0, R]` the superlevel set `{0 < r < R : ℓ(r) ≥ u}` is an interval
with left endpoint `0`; its length `ζ(u)` is `superLen R ℓ u`. If `ℓ` is concave with
`ℓ(0) = 1` then `ζ` is concave on `[0, 1]`, and integrating first over `0 < r < ζ(u)` gives the
identities (8.5):
`∫₀¹ ζ = ∫₀^R ℓ`, `∫₀¹ q u^{q-1} ζ(u) du = ∫₀^R ℓ^q`, `∫₀¹ ζ³ = 3 ∫₀^R r² ℓ(r) dr`.
-/
import BNT.Planar.SquareComparison.Basic

open MeasureTheory Real Set

namespace BNT

namespace SquareComparison

/-- The integral over `(0, B)` of a function cut off by a predicate which holds on `(0, s)` and
fails on `(s, B)`. -/
theorem integral_ite_cut {h : ℝ → ℝ} {P : ℝ → Prop} [DecidablePred P] {s B : ℝ} (hs : 0 ≤ s)
    (hsB : s ≤ B) (h1 : ∀ x ∈ Ioo 0 s, P x) (h2 : ∀ x ∈ Ioo s B, ¬P x) :
    ∫ x in (0 : ℝ)..B, (if P x then h x else 0) = ∫ x in (0 : ℝ)..s, h x := by
  rw [intervalIntegral.integral_of_le (hs.trans hsB), intervalIntegral.integral_of_le hs]
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioc 0 B →
      (if P x then h x else 0) = (Ioc 0 s).indicator h x := by
    have e1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ s := compl_mem_ae_iff.mpr (measure_singleton s)
    have e2 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ B := compl_mem_ae_iff.mpr (measure_singleton B)
    filter_upwards [e1, e2] with x hxs hxB hx
    rcases lt_or_gt_of_ne hxs with hlt | hgt
    · rw [ite_eq_left (h1 x ⟨hx.1, hlt⟩), indicator_of_mem (show x ∈ Ioc 0 s from ⟨hx.1, hlt.le⟩)]
    · rw [ite_eq_right (h2 x ⟨hgt, lt_of_le_of_ne hx.2 hxB⟩),
        indicator_of_notMem (fun h' : x ∈ Ioc 0 s => absurd h'.2 (not_le.2 hgt))]
  rw [setIntegral_congr_ae measurableSet_Ioc hae, setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hsB)]

/-- The length `ζ(u)` of the superlevel set `{0 < r < R : ℓ(r) ≥ u}`. -/
noncomputable def superLen (R : ℝ) (ℓ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, if u ≤ ℓ r then (1 : ℝ) else 0

variable {R : ℝ} {ℓ : ℝ → ℝ}

theorem superLen_integrand_antitoneOn (hanti : AntitoneOn ℓ (Icc 0 R)) (u : ℝ) :
    AntitoneOn (fun r => if u ≤ ℓ r then (1 : ℝ) else 0) (Icc 0 R) := by
  intro a ha b hb hab
  dsimp only
  by_cases h : u ≤ ℓ b
  · rw [ite_eq_left h, ite_eq_left (h.trans (hanti ha hb hab))]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

theorem superLen_integrand_intervalIntegrable (hR : 0 < R) (hanti : AntitoneOn ℓ (Icc 0 R))
    (u : ℝ) : IntervalIntegrable (fun r => if u ≤ ℓ r then (1 : ℝ) else 0) volume 0 R :=
  AntitoneOn.intervalIntegrable (by
    rw [uIcc_of_le hR.le]
    exact superLen_integrand_antitoneOn hanti u)

theorem superLen_nonneg (hR : 0 < R) (u : ℝ) : 0 ≤ superLen R ℓ u :=
  intervalIntegral.integral_nonneg hR.le (fun r _ => by split_ifs <;> norm_num)

theorem superLen_le (hR : 0 < R) (hanti : AntitoneOn ℓ (Icc 0 R)) (u : ℝ) :
    superLen R ℓ u ≤ R := by
  have h := intervalIntegral.integral_mono_on hR.le
    (superLen_integrand_intervalIntegrable hR hanti u) (intervalIntegrable_const (c := (1 : ℝ)))
    (fun r _ => by split_ifs <;> norm_num)
  simpa [superLen] using h

/-- Points of the superlevel set are at most `ζ(u)`. -/
theorem le_superLen (hR : 0 < R) (hanti : AntitoneOn ℓ (Icc 0 R)) {u r : ℝ}
    (hr : r ∈ Icc 0 R) (hu : u ≤ ℓ r) : r ≤ superLen R ℓ u := by
  have e : ∫ x in (0 : ℝ)..R, (if x ≤ r then (1 : ℝ) else 0) = r := by
    rw [integral_ite_cut (h := fun _ => (1 : ℝ)) hr.1 hr.2 (fun x hx => hx.2.le)
      (fun x hx => not_le.2 hx.1)]
    simp
  have hi : IntervalIntegrable (fun x : ℝ => if x ≤ r then (1 : ℝ) else 0) volume 0 R := by
    apply Antitone.intervalIntegrable
    intro a b hab
    dsimp only
    by_cases h : b ≤ r
    · rw [ite_eq_left h, ite_eq_left (hab.trans h)]
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  rw [← e]
  apply intervalIntegral.integral_mono_on hR.le hi
    (superLen_integrand_intervalIntegrable hR hanti u)
  intro x hx
  by_cases h : x ≤ r
  · rw [ite_eq_left h, ite_eq_left (hu.trans (hanti hx hr h))]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

/-- Points outside the superlevel set are at least `ζ(u)`. -/
theorem superLen_le_of_lt (hR : 0 < R) (hanti : AntitoneOn ℓ (Icc 0 R)) {u r : ℝ}
    (hr : r ∈ Icc 0 R) (hu : ℓ r < u) : superLen R ℓ u ≤ r := by
  have e : ∫ x in (0 : ℝ)..R, (if x < r then (1 : ℝ) else 0) = r := by
    rw [integral_ite_cut (h := fun _ => (1 : ℝ)) hr.1 hr.2 (fun x hx => hx.2)
      (fun x hx => not_lt.2 hx.1.le)]
    simp
  have hi : IntervalIntegrable (fun x : ℝ => if x < r then (1 : ℝ) else 0) volume 0 R := by
    apply Antitone.intervalIntegrable
    intro a b hab
    dsimp only
    by_cases h : b < r
    · rw [ite_eq_left h, ite_eq_left (lt_of_le_of_lt hab h)]
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  rw [← e]
  apply intervalIntegral.integral_mono_on hR.le
    (superLen_integrand_intervalIntegrable hR hanti u) hi
  intro x hx
  by_cases h : x < r
  · rw [ite_eq_left h]
    split_ifs <;> norm_num
  · rw [ite_eq_right h, ite_eq_right (not_le.2 (lt_of_le_of_lt (hanti hr hx (not_lt.1 h)) hu))]

theorem le_of_lt_superLen (hR : 0 < R) (hanti : AntitoneOn ℓ (Icc 0 R)) {u r : ℝ}
    (hr : r ∈ Icc 0 R) (h : r < superLen R ℓ u) : u ≤ ℓ r := by
  by_contra hu
  exact absurd (superLen_le_of_lt hR hanti hr (not_le.1 hu)) (not_le.2 h)

theorem lt_of_superLen_lt (hR : 0 < R) (hanti : AntitoneOn ℓ (Icc 0 R)) {u r : ℝ}
    (hr : r ∈ Icc 0 R) (h : superLen R ℓ u < r) : ℓ r < u := by
  by_contra hu
  exact absurd (le_superLen hR hanti hr (not_lt.1 hu)) (not_le.2 h)

theorem superLen_antitone (hR : 0 < R) (hanti : AntitoneOn ℓ (Icc 0 R)) :
    Antitone (superLen R ℓ) := by
  intro u v huv
  apply intervalIntegral.integral_mono_on hR.le
    (superLen_integrand_intervalIntegrable hR hanti v)
    (superLen_integrand_intervalIntegrable hR hanti u)
  intro x _
  by_cases h : v ≤ ℓ x
  · rw [ite_eq_left h, ite_eq_left (huv.trans h)]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

/-- The superlevel length of a concave nonincreasing function with `ℓ(0) = 1` is concave on
`[0, 1]`. -/
theorem superLen_concaveOn (hR : 0 < R) (hconc : ConcaveOn ℝ (Icc 0 R) ℓ)
    (hanti : AntitoneOn ℓ (Icc 0 R)) (h0 : ℓ 0 = 1) :
    ConcaveOn ℝ (Icc 0 1) (superLen R ℓ) := by
  refine ⟨convex_Icc 0 1, fun u₁ hu₁ u₂ hu₂ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  apply le_of_forall_pos_le_add
  intro ε hε
  have key : ∀ u ∈ Icc (0 : ℝ) 1, max (superLen R ℓ u - ε) 0 ∈ Icc 0 R ∧
      u ≤ ℓ (max (superLen R ℓ u - ε) 0) := by
    intro u hu
    have hmem : max (superLen R ℓ u - ε) 0 ∈ Icc 0 R :=
      ⟨le_max_right _ _, max_le (by linarith [superLen_le hR hanti u]) hR.le⟩
    refine ⟨hmem, ?_⟩
    by_cases h : 0 < superLen R ℓ u - ε
    · apply le_of_lt_superLen hR hanti hmem
      rw [max_eq_left h.le]
      linarith
    · rw [max_eq_right (not_lt.1 h), h0]
      exact hu.2
  obtain ⟨hr₁, hℓ₁⟩ := key u₁ hu₁
  obtain ⟨hr₂, hℓ₂⟩ := key u₂ hu₂
  have hc := hconc.2 hr₁ hr₂ ha hb hab
  simp only [smul_eq_mul] at hc
  have hmem := hconc.1 hr₁ hr₂ ha hb hab
  simp only [smul_eq_mul] at hmem
  have hle := le_superLen hR hanti hmem (u := a * u₁ + b * u₂)
    (le_trans (add_le_add (mul_le_mul_of_nonneg_left hℓ₁ ha) (mul_le_mul_of_nonneg_left hℓ₂ hb))
      hc)
  have h1 : a * (superLen R ℓ u₁ - ε) ≤ a * max (superLen R ℓ u₁ - ε) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) ha
  have h2 : b * (superLen R ℓ u₂ - ε) ≤ b * max (superLen R ℓ u₂ - ε) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hb
  have h3 : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- Exchanging the order of integration over the subgraph of `ℓ`. -/
theorem integral_swap_subgraph (hℓ : Measurable ℓ) (hR : 0 ≤ R) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 R) (hg : IntervalIntegrable g volume 0 1) :
    ∫ r in (0 : ℝ)..R, (∫ u in (0 : ℝ)..1, if u ≤ ℓ r then f r * g u else 0) =
      ∫ u in (0 : ℝ)..1, (∫ r in (0 : ℝ)..R, if u ≤ ℓ r then f r * g u else 0) := by
  simp only [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le zero_le_one]
  apply integral_integral_swap
  have h1 : Integrable (fun p : ℝ × ℝ => f p.1 * g p.2)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 1))) :=
    Integrable.mul_prod ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1 hf)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hg)
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ ℓ p.1} :=
    measurableSet_le measurable_snd (hℓ.comp measurable_fst)
  convert h1.indicator h2 using 1
  ext ⟨r, u⟩
  simp [Set.indicator, Function.uncurry]

/-- The layer-cake identity: integrating over the subgraph of `ℓ` first in `u` and then in `r`,
or first in `r` and then in `u`. -/
theorem layer_cake (hR : 0 < R) (hℓ : Measurable ℓ) (hanti : AntitoneOn ℓ (Icc 0 R))
    (hℓ0 : ∀ r ∈ Icc 0 R, 0 ≤ ℓ r) (hℓ1 : ∀ r ∈ Icc 0 R, ℓ r ≤ 1) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 R) (hg : IntervalIntegrable g volume 0 1) :
    ∫ r in (0 : ℝ)..R, f r * (∫ u in (0 : ℝ)..ℓ r, g u) =
      ∫ u in (0 : ℝ)..1, (∫ r in (0 : ℝ)..superLen R ℓ u, f r) * g u := by
  have e1 : ∫ r in (0 : ℝ)..R, f r * (∫ u in (0 : ℝ)..ℓ r, g u) =
      ∫ r in (0 : ℝ)..R, (∫ u in (0 : ℝ)..1, if u ≤ ℓ r then f r * g u else 0) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hR.le] at hr
    dsimp only
    rw [integral_ite_cut (h := fun u => f r * g u) (hℓ0 r hr) (hℓ1 r hr) (fun x hx => hx.2.le)
      (fun x hx => not_le.2 hx.1), intervalIntegral.integral_const_mul]
  have e2 : ∫ u in (0 : ℝ)..1, (∫ r in (0 : ℝ)..superLen R ℓ u, f r) * g u =
      ∫ u in (0 : ℝ)..1, (∫ r in (0 : ℝ)..R, if u ≤ ℓ r then f r * g u else 0) := by
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [integral_ite_cut (h := fun r => f r * g u) (superLen_nonneg hR u) (superLen_le hR hanti u)
      (fun x hx => le_of_lt_superLen hR hanti
        ⟨hx.1.le, hx.2.le.trans (superLen_le hR hanti u)⟩ hx.2)
      (fun x hx => not_le.2 (lt_of_superLen_lt hR hanti
        ⟨(superLen_nonneg hR u).trans hx.1.le, hx.2.le⟩ hx.1)),
      intervalIntegral.integral_mul_const]
  rw [e1, e2]
  exact integral_swap_subgraph hℓ hR.le hf hg

end SquareComparison

end BNT
