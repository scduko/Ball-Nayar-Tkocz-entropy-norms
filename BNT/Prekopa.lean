/-
# Prékopa's theorem: integrating out a real variable preserves log-concavity

We prove the one-dimensional Prékopa–Leindler inequality and deduce that if `f : E × ℝ → ℝ`
is log-concave then so is `x ↦ ∫ y, f (x, y)`.
-/
import BNT.Defs

open MeasureTheory Real Set Filter
open scoped Pointwise Topology

namespace BNT

section Basic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma IsLogConcave.nonneg {f : E → ℝ} (hf : IsLogConcave f) (x : E) : 0 ≤ f x := hf.1 x

/-- Strict superlevel sets of a log-concave function are convex. -/
lemma IsLogConcave.convex_superlevel {f : E → ℝ} (hf : IsLogConcave f) (s : ℝ) :
    Convex ℝ {x | s < f x} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  rcases lt_or_ge s 0 with hs | hs
  · exact hs.trans_le (hf.nonneg _)
  have hθ : a = 1 - b := by linarith
  subst hθ
  have key := hf.2 x y b hb (by linarith)
  have hx0 : 0 < f x := hs.trans_lt hx
  have hy0 : 0 < f y := hs.trans_lt hy
  refine lt_of_lt_of_le ?_ key
  rcases hs.eq_or_lt with h0 | hs'
  · subst h0
    positivity
  calc s = s ^ (1 - b) * s ^ b := by
        rw [← Real.rpow_add hs']; simp
    _ < f x ^ (1 - b) * f y ^ b := by
        rcases eq_or_lt_of_le hb with hb0 | hb0
        · subst hb0; simp [hx]
        rcases eq_or_lt_of_le (show b ≤ 1 by linarith) with hb1 | hb1
        · subst hb1; simp [hy]
        exact mul_lt_mul'' (Real.rpow_lt_rpow hs'.le hx (by linarith))
          (Real.rpow_lt_rpow hs'.le hy hb0) (by positivity) (by positivity)

/-- Composition of a log-concave function with a linear map is log-concave. -/
lemma IsLogConcave.comp_linearMap {F' : Type*} [AddCommGroup F'] [Module ℝ F']
    {f : E → ℝ} (hf : IsLogConcave f) (g : F' →ₗ[ℝ] E) : IsLogConcave (f ∘ g) := by
  refine ⟨fun x => hf.nonneg _, fun x y θ h0 h1 => ?_⟩
  simpa [map_add, map_smul] using hf.2 (g x) (g y) θ h0 h1

/-- A section of a log-concave function is log-concave. -/
lemma IsLogConcave.section_snd {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E × ℝ → ℝ} (hf : IsLogConcave f) (x : E) : IsLogConcave (fun y => f (x, y)) := by
  refine ⟨fun y => hf.nonneg _, fun y y' θ h0 h1 => ?_⟩
  have := hf.2 (x, y) (x, y') θ h0 h1
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  convert this using 2
  ext <;> simp [← add_smul]

end Basic

/-- A log-concave function on `ℝ` is measurable (its strict superlevel sets are intervals). -/
lemma IsLogConcave.measurable {f : ℝ → ℝ} (hf : IsLogConcave f) : Measurable f := by
  refine measurable_of_Ioi fun s => ?_
  have : f ⁻¹' Ioi s = {x | s < f x} := rfl
  rw [this]
  exact (hf.convex_superlevel s).ordConnected.measurableSet

/-! ### One-dimensional Brunn–Minkowski and the normalized Prékopa–Leindler inequality -/

/-- The translates `(A ∩ Iio a) + b` and `a + (B ∩ Ici b)` of pieces of `A`, `B` lie in `A + B`
on either side of `a + b`. -/
lemma volume_inter_Iio_add_inter_Ici_le {A B : Set ℝ} {a b : ℝ} (ha : a ∈ A) (hb : b ∈ B) :
    volume (A ∩ Iio a) + volume (B ∩ Ici b) ≤ volume (A + B) := by
  set m := a + b
  have h1 : volume (A ∩ Iio a) ≤ volume ((A + B) ∩ Iio m) := by
    calc volume (A ∩ Iio a) = volume ((fun x => x + b) '' (A ∩ Iio a)) := by
          rw [Set.image_add_right, measure_preimage_add_right]
      _ ≤ _ := by
          apply measure_mono
          rintro _ ⟨x, ⟨hxA, hxa⟩, rfl⟩
          refine ⟨Set.add_mem_add hxA hb, ?_⟩
          simp only [mem_Iio] at hxa ⊢
          linarith
  have h2 : volume (B ∩ Ici b) ≤ volume ((A + B) \ Iio m) := by
    calc volume (B ∩ Ici b) = volume ((fun y => a + y) '' (B ∩ Ici b)) := by
          rw [Set.image_add_left, measure_preimage_add]
      _ ≤ _ := by
          apply measure_mono
          rintro _ ⟨y, ⟨hyB, hyb⟩, rfl⟩
          refine ⟨Set.add_mem_add ha hyB, ?_⟩
          simp only [mem_Iio, not_lt, mem_Ici] at hyb ⊢
          linarith
  calc _ ≤ volume ((A + B) ∩ Iio m) + volume ((A + B) \ Iio m) := add_le_add h1 h2
    _ = _ := measure_inter_add_sdiff _ measurableSet_Iio

/-- `volume A` is approximated by the parts of `A` lying strictly below points of `A`. -/
lemma volume_le_iSup_inter_Iio {A : Set ℝ} (hA : A.Nonempty) :
    volume A ≤ ⨆ a : A, volume (A ∩ Iio (a : ℝ)) := by
  by_cases hbdd : BddAbove A
  · set M := sSup A
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨a, haA, ha⟩ := exists_lt_of_lt_csSup hA (show M - ε < M by linarith)
    calc volume A ≤ volume (A ∩ Iio a ∪ Icc a M) := by
          apply measure_mono
          intro x hx
          by_cases hxa : x < a
          · exact Or.inl ⟨hx, hxa⟩
          · exact Or.inr ⟨not_lt.1 hxa, le_csSup hbdd hx⟩
      _ ≤ volume (A ∩ Iio a) + volume (Icc a M) := measure_union_le _ _
      _ ≤ (⨆ a : A, volume (A ∩ Iio (a : ℝ))) + ε := by
          gcongr
          · exact le_iSup (fun a : A => volume (A ∩ Iio (a : ℝ))) ⟨a, haA⟩
          · rw [Real.volume_Icc, ← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [not_bddAbove_iff] at hbdd
    calc volume A = volume (⋃ n : ℕ, A ∩ Iio (n : ℝ)) := by
          congr 1
          ext x
          simp only [mem_iUnion, mem_inter_iff, mem_Iio, exists_and_left, iff_self_and]
          exact fun _ => exists_nat_gt x
      _ = ⨆ n : ℕ, volume (A ∩ Iio (n : ℝ)) := by
          refine Monotone.measure_iUnion fun n n' hn => ?_
          exact inter_subset_inter_right _ (Iio_subset_Iio (Nat.cast_le.2 hn))
      _ ≤ _ := by
          refine iSup_le fun n => ?_
          obtain ⟨a, haA, hna⟩ := hbdd n
          exact (measure_mono (inter_subset_inter_right _ (Iio_subset_Iio hna.le))).trans
            (le_iSup (fun a : A => volume (A ∩ Iio (a : ℝ))) ⟨a, haA⟩)

/-- `volume B` is approximated by the parts of `B` lying above points of `B`. -/
lemma volume_le_iSup_inter_Ici {B : Set ℝ} (hB : B.Nonempty) :
    volume B ≤ ⨆ b : B, volume (B ∩ Ici (b : ℝ)) := by
  by_cases hbdd : BddBelow B
  · set M := sInf B
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨b, hbB, hb⟩ := exists_lt_of_csInf_lt hB (show M < M + ε by linarith)
    calc volume B ≤ volume (B ∩ Ici b ∪ Icc M b) := by
          apply measure_mono
          intro x hx
          by_cases hxb : b ≤ x
          · exact Or.inl ⟨hx, hxb⟩
          · exact Or.inr ⟨csInf_le hbdd hx, (not_le.1 hxb).le⟩
      _ ≤ volume (B ∩ Ici b) + volume (Icc M b) := measure_union_le _ _
      _ ≤ (⨆ b : B, volume (B ∩ Ici (b : ℝ))) + ε := by
          gcongr
          · exact le_iSup (fun b : B => volume (B ∩ Ici (b : ℝ))) ⟨b, hbB⟩
          · rw [Real.volume_Icc, ← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [not_bddBelow_iff] at hbdd
    calc volume B = volume (⋃ n : ℕ, B ∩ Ici (-(n : ℝ))) := by
          congr 1
          ext x
          simp only [mem_iUnion, mem_inter_iff, mem_Ici, exists_and_left, iff_self_and]
          intro _
          obtain ⟨n, hn⟩ := exists_nat_gt (-x)
          exact ⟨n, by linarith⟩
      _ = ⨆ n : ℕ, volume (B ∩ Ici (-(n : ℝ))) := by
          refine Monotone.measure_iUnion fun n n' hn => ?_
          exact inter_subset_inter_right _ (Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 hn)))
      _ ≤ _ := by
          refine iSup_le fun n => ?_
          obtain ⟨b, hbB, hnb⟩ := hbdd (-(n : ℝ))
          exact (measure_mono (inter_subset_inter_right _ (Ici_subset_Ici.2 hnb.le))).trans
            (le_iSup (fun b : B => volume (B ∩ Ici (b : ℝ))) ⟨b, hbB⟩)

/-- One-dimensional **Brunn–Minkowski** inequality (for arbitrary nonempty sets, with outer
measures). -/
theorem volume_add_le_volume_add {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty) :
    volume A + volume B ≤ volume (A + B) := by
  have := hA.to_subtype
  have := hB.to_subtype
  calc volume A + volume B ≤ (⨆ a : A, volume (A ∩ Iio (a : ℝ))) +
        ⨆ b : B, volume (B ∩ Ici (b : ℝ)) :=
        add_le_add (volume_le_iSup_inter_Iio hA) (volume_le_iSup_inter_Ici hB)
    _ ≤ volume (A + B) := ENNReal.iSup_add_iSup_le fun a b =>
        volume_inter_Iio_add_inter_Ici_le a.2 b.2

/-- Weighted one-dimensional Brunn–Minkowski inequality. -/
theorem volume_smul_add_smul_ge {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ENNReal.ofReal (1 - θ) * volume A + ENNReal.ofReal θ * volume B ≤
      volume ((1 - θ) • A + θ • B) := by
  have := volume_add_le_volume_add (hA.smul_set (a := 1 - θ)) (hB.smul_set (a := θ))
  rwa [Measure.addHaar_smul_of_nonneg _ (by linarith), Measure.addHaar_smul_of_nonneg _ h0,
    Module.finrank_self, pow_one, pow_one] at this

/-- Prékopa–Leindler for `f, g` with supremum `1`, in the stronger arithmetic-mean form,
proved via the layer-cake formula and Brunn–Minkowski for the superlevel sets. -/
lemma prekopa_leindler_normalized {f g h : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hh : ∀ x, 0 ≤ h x) (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1)
    (hfs : ∀ s < 1, ∃ x, s < f x) (hgs : ∀ s < 1, ∃ x, s < g x)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hfgh : ∀ x y, f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) * x + θ * y)) :
    ENNReal.ofReal (1 - θ) * (∫⁻ x, ENNReal.ofReal (f x)) +
      ENNReal.ofReal θ * (∫⁻ x, ENNReal.ofReal (g x)) ≤ ∫⁻ x, ENNReal.ofReal (h x) := by
  rw [lintegral_eq_lintegral_meas_lt (μ := volume) (ae_of_all _ hf) hfm.aemeasurable,
    lintegral_eq_lintegral_meas_lt (μ := volume) (ae_of_all _ hg) hgm.aemeasurable,
    lintegral_eq_lintegral_meas_lt (μ := volume) (ae_of_all _ hh) hhm.aemeasurable]
  calc _ ≤ ∫⁻ t in Ioi 0, (ENNReal.ofReal (1 - θ) * volume {x | t < f x} +
        ENNReal.ofReal θ * volume {x | t < g x}) :=
        le_trans (add_le_add (lintegral_const_mul_le _ _) (lintegral_const_mul_le _ _))
          (le_lintegral_add _ _)
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        rcases lt_or_ge t 1 with ht1 | ht1
        · refine (volume_smul_add_smul_ge (A := {x | t < f x}) (B := {x | t < g x})
            (hfs t ht1) (hgs t ht1) hθ0.le hθ1.le).trans
            (measure_mono ?_)
          rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
          simp only [mem_ofPred_eq, smul_eq_mul] at hx hy ⊢
          refine lt_of_lt_of_le ?_ (hfgh x y)
          calc t = t ^ (1 - θ) * t ^ θ := by
                rw [← Real.rpow_add ht0, sub_add_cancel, Real.rpow_one]
            _ < f x ^ (1 - θ) * g y ^ θ :=
                mul_lt_mul'' (Real.rpow_lt_rpow ht0.le hx (by linarith))
                  (Real.rpow_lt_rpow ht0.le hy hθ0) (by positivity) (by positivity)
        · have hfe : {x | t < f x} = ∅ :=
            eq_empty_of_forall_notMem fun x hx => absurd ((hf1 x).trans ht1) (not_le.2 hx)
          have hge : {x | t < g x} = ∅ :=
            eq_empty_of_forall_notMem fun x hx => absurd ((hg1 x).trans ht1) (not_le.2 hx)
          simp [hfe, hge]

/-- Prékopa–Leindler for `f, g` bounded above, obtained from the normalized version by scaling
and the weighted AM–GM inequality. -/
lemma prekopa_leindler_of_bddAbove {f g h : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hh : ∀ x, 0 ≤ h x) (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    (hfb : BddAbove (range f)) (hgb : BddAbove (range g))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hfgh : ∀ x y, f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) * x + θ * y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ (1 - θ) * (∫⁻ x, ENNReal.ofReal (g x)) ^ θ ≤
      ∫⁻ x, ENNReal.ofReal (h x) := by
  set a := ⨆ x, f x
  set b := ⨆ x, g x
  have hfa : ∀ x, f x ≤ a := fun x => le_ciSup hfb x
  have hgb' : ∀ x, g x ≤ b := fun x => le_ciSup hgb x
  rcases ((hf 0).trans (hfa 0)).eq_or_lt with ha | ha
  · have : ∀ x, f x = 0 := fun x => le_antisymm (ha ▸ hfa x) (hf x)
    simp [this, ENNReal.zero_rpow_of_pos (show 0 < 1 - θ by linarith)]
  rcases ((hg 0).trans (hgb' 0)).eq_or_lt with hb | hb
  · have : ∀ x, g x = 0 := fun x => le_antisymm (hb ▸ hgb' x) (hg x)
    simp [this, ENNReal.zero_rpow_of_pos hθ0]
  set c := a ^ (1 - θ) * b ^ θ with hc_def
  have hc : 0 < c := by positivity
  have key := prekopa_leindler_normalized (f := fun x => f x / a) (g := fun x => g x / b)
    (h := fun x => h x / c) (fun x => div_nonneg (hf x) ha.le) (fun x => div_nonneg (hg x) hb.le)
    (fun x => div_nonneg (hh x) hc.le) (hfm.div_const a) (hgm.div_const b) (hhm.div_const c)
    (fun x => (div_le_one ha).2 (hfa x)) (fun x => (div_le_one hb).2 (hgb' x))
    (fun s hs => by
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show s * a < a by nlinarith)
      exact ⟨x, (lt_div_iff₀ ha).2 hx⟩)
    (fun s hs => by
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show s * b < b by nlinarith)
      exact ⟨x, (lt_div_iff₀ hb).2 hx⟩)
    hθ0 hθ1 (fun x y => by
      rw [Real.div_rpow (hf x) ha.le, Real.div_rpow (hg y) hb.le, div_mul_div_comm]
      exact div_le_div_of_nonneg_right (hfgh x y) hc.le)
  have scale : ∀ (u : ℝ → ℝ) (r : ℝ), 0 < r →
      ∫⁻ x, ENNReal.ofReal (u x) = ENNReal.ofReal r * ∫⁻ x, ENNReal.ofReal (u x / r) := by
    intro u r hr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    ext x
    rw [← ENNReal.ofReal_mul hr.le, mul_div_cancel₀ _ hr.ne']
  rw [scale f a ha, scale g b hb, scale h c hc,
    ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ 1 - θ),
    ENNReal.mul_rpow_of_nonneg _ _ hθ0.le,
    ENNReal.ofReal_rpow_of_nonneg ha.le (by linarith), ENNReal.ofReal_rpow_of_nonneg hb.le hθ0.le]
  set F := ∫⁻ x, ENNReal.ofReal (f x / a)
  set G := ∫⁻ x, ENNReal.ofReal (g x / b)
  set H := ∫⁻ x, ENNReal.ofReal (h x / c)
  have amgm := ENNReal.geom_mean_le_arith_mean2_weighted (1 - θ).toNNReal θ.toNNReal F G
    (by rw [← Real.toNNReal_add (by linarith) hθ0.le]; simp)
  rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hθ0.le] at amgm
  calc ENNReal.ofReal (a ^ (1 - θ)) * F ^ (1 - θ) * (ENNReal.ofReal (b ^ θ) * G ^ θ)
      = ENNReal.ofReal c * (F ^ (1 - θ) * G ^ θ) := by
        rw [hc_def, ENNReal.ofReal_mul (by positivity)]; ring
    _ ≤ ENNReal.ofReal c * H := by
        gcongr
        exact amgm.trans key

/-- **Prékopa–Leindler inequality** in dimension one. -/
theorem prekopa_leindler {f g h : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hh : ∀ x, 0 ≤ h x) (hfm : Measurable f) (hgm : Measurable g) (hhm : Measurable h)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hfgh : ∀ x y, f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) * x + θ * y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ (1 - θ) * (∫⁻ x, ENNReal.ofReal (g x)) ^ θ ≤
      ∫⁻ x, ENNReal.ofReal (h x) := by
  rcases hθ0.eq_or_lt with rfl | hθ0'
  · simp only [sub_zero, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    simpa using hfgh x 0
  rcases hθ1.eq_or_lt with rfl | hθ1'
  · simp only [sub_self, ENNReal.rpow_one, ENNReal.rpow_zero, one_mul]
    refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    simpa using hfgh 0 y
  -- truncate `f` and `g` at height `n`
  have hbound : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal (min (f x) n)) ^ (1 - θ) *
      (∫⁻ x, ENNReal.ofReal (min (g x) n)) ^ θ ≤ ∫⁻ x, ENNReal.ofReal (h x) := fun n =>
    prekopa_leindler_of_bddAbove (fun x => le_min (hf x) n.cast_nonneg)
      (fun x => le_min (hg x) n.cast_nonneg) hh (hfm.min measurable_const)
      (hgm.min measurable_const) hhm ⟨n, by rintro _ ⟨x, rfl⟩; exact min_le_right _ _⟩
      ⟨n, by rintro _ ⟨x, rfl⟩; exact min_le_right _ _⟩ hθ0' hθ1' fun x y =>
      (mul_le_mul
        (Real.rpow_le_rpow (le_min (hf x) n.cast_nonneg) (min_le_left _ _) (by linarith))
        (Real.rpow_le_rpow (le_min (hg y) n.cast_nonneg) (min_le_left _ _) hθ0)
        (Real.rpow_nonneg (le_min (hg y) n.cast_nonneg) _) (Real.rpow_nonneg (hf x) _)).trans
        (hfgh x y)
  have trunc : ∀ u : ℝ → ℝ, Measurable u → Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal
      (min (u x) n)) atTop (𝓝 (∫⁻ x, ENNReal.ofReal (u x))) := by
    intro u hu
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hu.min measurable_const).ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun x n m hnm => ENNReal.ofReal_le_ofReal
        (min_le_min_left _ (Nat.cast_le.2 hnm))) (ae_of_all _ fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈u x⌉₊] with n hn
    rw [min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))]
  by_cases hF : ∫⁻ x, ENNReal.ofReal (f x) = 0
  · rw [hF, ENNReal.zero_rpow_of_pos (by linarith), zero_mul]
    exact zero_le
  by_cases hG : ∫⁻ x, ENNReal.ofReal (g x) = 0
  · rw [hG, ENNReal.zero_rpow_of_pos hθ0', mul_zero]
    exact zero_le
  have hlim := ENNReal.Tendsto.mul
    (((ENNReal.continuous_rpow_const (y := 1 - θ)).tendsto _).comp (trunc f hfm))
    (Or.inl ?_) (((ENNReal.continuous_rpow_const (y := θ)).tendsto _).comp (trunc g hgm))
    (Or.inl ?_)
  · exact le_of_tendsto' hlim hbound
  · rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h0, _⟩ | ⟨_, h0⟩)
    exacts [hF h0, by linarith]
  · rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h0, _⟩ | ⟨_, h0⟩)
    exacts [hG h0, by linarith]

/-- **Prékopa's theorem** (one real variable integrated out), integrable version. -/
theorem IsLogConcave.integral_snd {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E × ℝ → ℝ} (hf : IsLogConcave f) (hint : ∀ x, Integrable (fun y => f (x, y))) :
    IsLogConcave (fun x => ∫ y, f (x, y)) := by
  have hnn : ∀ (z : E) (y : ℝ), 0 ≤ f (z, y) := fun z y => hf.nonneg _
  refine ⟨fun x => integral_nonneg (hnn x), fun x x' θ hθ0 hθ1 => ?_⟩
  have key := prekopa_leindler (f := fun y => f (x, y)) (g := fun y => f (x', y))
    (h := fun y => f ((1 - θ) • x + θ • x', y)) (hnn x) (hnn x') (hnn _)
    (hf.section_snd x).measurable (hf.section_snd x').measurable (hf.section_snd _).measurable
    hθ0 hθ1 (fun y y' => by
      have := hf.2 (x, y) (x', y') θ hθ0 hθ1
      simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using this)
  rw [← ofReal_integral_eq_lintegral_ofReal (hint x) (ae_of_all _ (hnn x)),
    ← ofReal_integral_eq_lintegral_ofReal (hint x') (ae_of_all _ (hnn x')),
    ← ofReal_integral_eq_lintegral_ofReal (hint _) (ae_of_all _ (hnn _)),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (hnn x)) (by linarith),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (hnn x')) hθ0,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg (hnn x)) _)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (hnn _))).1 key

end BNT
