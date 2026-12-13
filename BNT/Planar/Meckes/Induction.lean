/-
# Meckes' bound for centrally symmetric polygons by removing vertices (Section 8.3)

For a finite centrally symmetric set `T` of the plane, the determinant of second moments of
`K = conv T` is at most `|K|⁴ / 144`. The proof is by induction on the number of points of `T`.
A point lying in the convex hull of the others is removed together with its opposite. Otherwise
`T` is in convex position; a point `B ∈ T` together with its two neighbours `A`, `C` (the angular
extremes of the other points as seen from `B`) forms a configuration `BNT.Meckes.Config`, and
either `T = {±A, ±B}` spans a parallelogram, or the vertex motion of `BNT.Meckes.Config.exists_move`
produces a polygon with the same area, a determinant at least as large, and a redundant point.
-/
import BNT.Planar.Meckes.Move

open MeasureTheory Set
open scoped Pointwise

namespace BNT.Meckes

/-- A point of a centrally symmetric finite set lying in the convex hull of the other points can
be removed together with its opposite without changing the convex hull. -/
theorem exists_smaller_of_mem {T : Finset (ℝ × ℝ)} (hT : ∀ P ∈ T, -P ∈ T) {P : ℝ × ℝ}
    (hP : P ∈ T) (hPc : P ∈ convexHull ℝ ((T.erase P : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) :
    ∃ T₂ : Finset (ℝ × ℝ), (∀ Q ∈ T₂, -Q ∈ T₂) ∧ T₂.card < T.card ∧
      convexHull ℝ (T₂ : Set (ℝ × ℝ)) = convexHull ℝ (T : Set (ℝ × ℝ)) := by
  classical
  have hsymm : ∀ Q ∈ (T.erase P).erase (-P), -Q ∈ (T.erase P).erase (-P) := by
    intro Q hQ
    rw [Finset.mem_erase, Finset.mem_erase] at hQ ⊢
    obtain ⟨h1, h2, h3⟩ := hQ
    refine ⟨fun h => h2 (neg_injective h), fun h => h1 ?_, hT Q h3⟩
    rw [← h, neg_neg]
  have hcard : ((T.erase P).erase (-P)).card < T.card :=
    lt_of_le_of_lt Finset.card_erase_le (Finset.card_erase_lt_of_mem hP)
  refine ⟨(T.erase P).erase (-P), hsymm, hcard, ?_⟩
  have hsub : (((T.erase P).erase (-P) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆ T :=
    fun Q hQ => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hQ)
  have hK₂symm : ∀ x ∈ convexHull ℝ (((T.erase P).erase (-P) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)),
      -x ∈ convexHull ℝ (((T.erase P).erase (-P) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
    fun x hx => neg_mem_convexHull (fun Q hQ => hsymm Q hQ) hx
  have hPK₂ : P ∈ convexHull ℝ (((T.erase P).erase (-P) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    have hsub' : ((T.erase P : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
        insert (-P) (((T.erase P).erase (-P) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
      intro Q hQ
      by_cases hQP : Q = -P
      · left; exact hQP
      · right; exact Finset.mem_erase.mpr ⟨hQP, hQ⟩
    have hP' := convexHull_mono hsub' hPc
    rcases (((T.erase P).erase (-P) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)).eq_empty_or_nonempty with
      hemp | hne
    · exfalso
      rw [hemp, insert_empty_eq, convexHull_singleton, mem_singleton_iff] at hP'
      have hempty : ((T.erase P : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro Q hQ
        have hQ' := hsub' hQ
        rw [hemp, insert_empty_eq, mem_singleton_iff] at hQ'
        exact Finset.ne_of_mem_erase hQ (hQ'.trans hP'.symm)
      rw [hempty, convexHull_empty] at hPc
      exact hPc
    · rw [convexHull_insert hne] at hP'
      obtain ⟨a, ha, R, hR, hPR⟩ := mem_convexJoin.mp hP'
      rw [mem_singleton_iff] at ha
      rw [ha] at hPR
      obtain ⟨α, β, hα, hβ, hαβ, hcomb⟩ := hPR
      have h0 : (0 : ℝ × ℝ) ∈
          convexHull ℝ (((T.erase P).erase (-P) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
        zero_mem_of_symm (convex_convexHull ℝ _) hK₂symm hR
      have h1α : (0 : ℝ) < 1 + α := by linarith
      have hP_eq : P = (β / (1 + α)) • R + (1 - β / (1 + α)) • (0 : ℝ × ℝ) := by
        have h1 := congrArg Prod.fst hcomb
        have h2 := congrArg Prod.snd hcomb
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_neg, Prod.snd_neg] at h1 h2
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_zero, add_zero]
          field_simp
          linarith
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, mul_zero, add_zero]
          field_simp
          linarith
      have hmem : (β / (1 + α)) • R + (1 - β / (1 + α)) • (0 : ℝ × ℝ) ∈
          convexHull ℝ (((T.erase P).erase (-P) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
        refine (convex_convexHull ℝ _) hR h0 (div_nonneg hβ h1α.le) ?_ (by ring)
        rw [sub_nonneg, div_le_one h1α]
        linarith
      rwa [← hP_eq] at hmem
  apply Subset.antisymm (convexHull_mono hsub)
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  intro Q hQ
  by_cases hQP : Q = P
  · rw [hQP]; exact hPK₂
  by_cases hQP' : Q = -P
  · rw [hQP']; exact hK₂symm P hPK₂
  · exact subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hQP', Finset.mem_erase.mpr ⟨hQP, hQ⟩⟩)

/-- A finite centrally symmetric set contained in a line through the origin has a null convex
hull. -/
theorem volume_convexHull_eq_zero {T : Finset (ℝ × ℝ)}
    (h : ∀ P ∈ T, ∀ Q ∈ T, det2 P Q = 0) : volume (convexHull ℝ (T : Set (ℝ × ℝ))) = 0 := by
  obtain ⟨d, hd, hT⟩ : ∃ d : ℝ × ℝ, d ≠ 0 ∧ ∀ P ∈ T, det2 d P = 0 := by
    by_cases h0 : ∃ P ∈ T, P ≠ 0
    · obtain ⟨P, hP, hP0⟩ := h0
      exact ⟨P, hP0, fun Q hQ => h P hP Q hQ⟩
    · push Not at h0
      exact ⟨(1, 0), by simp, fun P hP => by rw [h0 P hP]; simp [det2]⟩
  refine measure_mono_null (convexHull_min ?_ (convex_hyperplane (isLinearMap_det2 d) 0))
    (volume_det2_eq d hd 0)
  exact fun P hP => hT P hP

/-- The angular extremes of a finite set as seen from a point `B` strictly separated from it by
a line. -/
theorem exists_angular_extremes {T' : Finset (ℝ × ℝ)} (hne : T'.Nonempty) {B : ℝ × ℝ}
    {f₁ f₂ : ℝ} (hf : ∀ P ∈ T', 0 < f₁ * (P.1 - B.1) + f₂ * (P.2 - B.2)) :
    ∃ A ∈ T', ∃ C ∈ T', (∀ P ∈ T', 0 ≤ det2 (A - B) (P - B)) ∧
      (∀ P ∈ T', 0 ≤ det2 (P - B) (C - B)) ∧
      (det2 (A - B) (C - B) = 0 → ∀ P ∈ T', det2 (A - B) (P - B) = 0) := by
  have hfpos : 0 < f₁ ^ 2 + f₂ ^ 2 := by
    obtain ⟨P, hP⟩ := hne
    have := hf P hP
    by_contra hcon
    have h1 : f₁ = 0 := by nlinarith [sq_nonneg f₁, sq_nonneg f₂]
    have h2 : f₂ = 0 := by nlinarith [sq_nonneg f₁, sq_nonneg f₂]
    rw [h1, h2] at this
    simp at this
  let s : ℝ × ℝ → ℝ := fun P =>
    (f₁ * (P.2 - B.2) - f₂ * (P.1 - B.1)) / (f₁ * (P.1 - B.1) + f₂ * (P.2 - B.2))
  have key : ∀ P ∈ T', ∀ Q ∈ T', (f₁ ^ 2 + f₂ ^ 2) * det2 (P - B) (Q - B) =
      (f₁ * (P.1 - B.1) + f₂ * (P.2 - B.2)) * (f₁ * (Q.1 - B.1) + f₂ * (Q.2 - B.2)) *
        (s Q - s P) := by
    intro P hP Q hQ
    have h1 := (hf P hP).ne'
    have h2 := (hf Q hQ).ne'
    simp only [s, det2, Prod.fst_sub, Prod.snd_sub]
    field_simp
    ring
  obtain ⟨A, hA, hAmin⟩ := T'.exists_min_image s hne
  obtain ⟨C, hC, hCmax⟩ := T'.exists_max_image s hne
  refine ⟨A, hA, C, hC, ?_, ?_, ?_⟩
  · intro P hP
    have h3 : 0 ≤ (f₁ * (A.1 - B.1) + f₂ * (A.2 - B.2)) * (f₁ * (P.1 - B.1) + f₂ * (P.2 - B.2)) *
        (s P - s A) :=
      mul_nonneg (mul_pos (hf A hA) (hf P hP)).le (sub_nonneg.mpr (hAmin P hP))
    rw [← key A hA P hP] at h3
    exact (mul_nonneg_iff_of_pos_left hfpos).mp h3
  · intro P hP
    have h3 : 0 ≤ (f₁ * (P.1 - B.1) + f₂ * (P.2 - B.2)) * (f₁ * (C.1 - B.1) + f₂ * (C.2 - B.2)) *
        (s C - s P) :=
      mul_nonneg (mul_pos (hf P hP) (hf C hC)).le (sub_nonneg.mpr (hCmax P hP))
    rw [← key P hP C hC] at h3
    exact (mul_nonneg_iff_of_pos_left hfpos).mp h3
  · intro h0 P hP
    have hAC := key A hA C hC
    rw [h0, mul_zero] at hAC
    have hsAC : s C = s A := by
      rcases mul_eq_zero.mp hAC.symm with h | h
      · exact absurd h (mul_pos (hf A hA) (hf C hC)).ne'
      · linarith
    have hsP : s P = s A := le_antisymm (hsAC ▸ hCmax P hP) (hAmin P hP)
    have hAP := key A hA P hP
    rw [hsP, sub_self, mul_zero] at hAP
    rcases mul_eq_zero.mp hAP with h | h
    · exact absurd h hfpos.ne'
    · exact h

/-- In a centrally symmetric finite set in convex position, not contained in a line, every point
`B` forms a configuration with its two neighbours. -/
theorem exists_config {T : Finset (ℝ × ℝ)} (hT : ∀ P ∈ T, -P ∈ T)
    (hpos : ∀ P ∈ T, P ∉ convexHull ℝ ((T.erase P : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))
    {B Q₀ : ℝ × ℝ} (hB : B ∈ T) (hQ₀ : Q₀ ∈ T) (hdet : det2 B Q₀ ≠ 0) :
    ∃ A C, Config ((T.erase B).erase (-B)) A C B := by
  classical
  have hmem : ∀ {P : ℝ × ℝ}, P ∈ (T.erase B).erase (-B) ↔ P ≠ -B ∧ P ≠ B ∧ P ∈ T := by
    intro P; rw [Finset.mem_erase, Finset.mem_erase]
  have hsymm : ∀ P ∈ (T.erase B).erase (-B), -P ∈ (T.erase B).erase (-B) := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hmem.mp hP
    refine hmem.mpr ⟨fun h => h2 (neg_injective h), fun h => h1 ?_, hT P h3⟩
    rw [← h, neg_neg]
  have hQ₀B : Q₀ ≠ B := by
    rintro rfl; exact hdet (det2_self _)
  have hQ₀B' : Q₀ ≠ -B := by
    rintro rfl; apply hdet; rw [det2_neg_right, det2_self, neg_zero]
  have hQ₀T' : Q₀ ∈ (T.erase B).erase (-B) := hmem.mpr ⟨hQ₀B', hQ₀B, hQ₀⟩
  have hBnot : B ∉ convexHull ℝ (((T.erase B).erase (-B) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
    fun hmemB => hpos B hB
      (convexHull_mono (fun P hP => Finset.mem_of_mem_erase hP) hmemB)
  have hclosed : IsClosed
      (convexHull ℝ (((T.erase B).erase (-B) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Finset.finite_toSet _)).isClosed
  obtain ⟨f, u, hfB, hfK⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hBnot
  have hfx : ∀ x : ℝ × ℝ, f x = f (1, 0) * x.1 + f (0, 1) * x.2 := by
    intro x
    have hx : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hf : ∀ P ∈ (T.erase B).erase (-B),
      0 < f (1, 0) * (P.1 - B.1) + f (0, 1) * (P.2 - B.2) := by
    intro P hP
    have h1 := hfK P (subset_convexHull ℝ _ hP)
    rw [hfx P] at h1
    rw [hfx B] at hfB
    linarith
  obtain ⟨A, hA, C, hC, hwA, hwC, hzero⟩ := exists_angular_extremes ⟨Q₀, hQ₀T'⟩ hf
  have hAT := hmem.mp hA
  have hCT := hmem.mp hC
  have hJ : 0 < det2 (A - B) (C - B) := by
    refine lt_of_le_of_ne (hwA C hC) (fun h0 => ?_)
    have e1 := hzero h0.symm Q₀ hQ₀T'
    have e2 := hzero h0.symm (-Q₀) (hsymm Q₀ hQ₀T')
    rw [det2_sub_right] at e1
    rw [det2_sub_right, det2_neg_right] at e2
    have e3 : det2 (A - B) B = 0 := by linarith
    have e4 : det2 (A - B) Q₀ = 0 := by linarith
    exact hAT.2.1 (sub_eq_zero.mp (eq_zero_of_det2_eq_zero e3 e4 hdet))
  have hJ' : det2 (C - A) B - det2 (C - A) A = det2 (A - B) (C - B) := by
    simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  have hapex : det2 (C - A) A < det2 (C - A) B := by linarith
  refine ⟨A, C, hsymm, hA, hC, ?_, hapex, hwA, hwC⟩
  intro P hP
  by_contra hlt
  push Not at hlt
  have hPT := hmem.mp hP
  apply hpos P hPT.2.2
  have hPA : A ≠ P := by
    rintro rfl; exact lt_irrefl _ hlt
  have hPC : C ≠ P := by
    rintro rfl; rw [Config.level_C] at hlt; exact lt_irrefl _ hlt
  have hPB : B ≠ P := fun h => hPT.2.1 h.symm
  have hAe : A ∈ convexHull ℝ ((T.erase P : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hPA, hAT.2.2⟩)
  have hBe : B ∈ convexHull ℝ ((T.erase P : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hPB, hB⟩)
  have hCe : C ∈ convexHull ℝ ((T.erase P : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hPC, hCT.2.2⟩)
  have hsum : det2 (A - B) (P - B) + det2 (P - B) (C - B) =
      det2 (C - A) B - det2 (C - A) P := by
    simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  have hJne := hJ.ne'
  have hcomb := combo3_mem (convex_convexHull ℝ _) hBe hAe hCe
    (a := (det2 (C - A) P - det2 (C - A) A) / det2 (A - B) (C - B))
    (b := det2 (P - B) (C - B) / det2 (A - B) (C - B))
    (c := det2 (A - B) (P - B) / det2 (A - B) (C - B))
    (div_nonneg (by linarith) hJ.le) (div_nonneg (hwC P hP) hJ.le)
    (div_nonneg (hwA P hP) hJ.le) (by field_simp; linarith)
  convert hcomb using 1
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    simp only [det2, Prod.fst_sub, Prod.snd_sub]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    simp only [det2, Prod.fst_sub, Prod.snd_sub]
    ring

/-- A point of the region on the line `AC` lies on the segment `AC`. -/
theorem mem_segment_of_level {A C B y : ℝ × ℝ} (hapex : det2 (C - A) A < det2 (C - A) B)
    (hy : y ∈ region A C B) (hlevel : det2 (C - A) y = det2 (C - A) A) : y ∈ segment ℝ A C := by
  obtain ⟨y₀, h1, a, b, ha, hb, hab, rfl⟩ := exists_cross hapex hy
  have hl : det2 (C - A) (a • B + b • y) = det2 (C - A) A := by
    obtain ⟨a', b', _, _, hab', h⟩ := h1
    rw [← h, det2_add_right, det2_smul_right, det2_smul_right, Config.level_C, ← add_mul, hab',
      one_mul]
  rw [det2_add_right, det2_smul_right, det2_smul_right, hlevel] at hl
  have ha0 : a = 0 := by
    have h2 : a * (det2 (C - A) B - det2 (C - A) A) = 0 := by
      have : b = 1 - a := by linarith
      rw [this] at hl
      linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · linarith
  have hb1 : b = 1 := by linarith
  rw [ha0, hb1, zero_smul, one_smul, zero_add] at h1
  exact h1

/-- **Meckes' bound** for the convex hull of a finite centrally symmetric set of the plane. -/
theorem momDet_le_of_symm : ∀ (n : ℕ) (T : Finset (ℝ × ℝ)), T.card ≤ n → (∀ P ∈ T, -P ∈ T) →
    momDet (convexHull ℝ (T : Set (ℝ × ℝ))) ≤
      volume.real (convexHull ℝ (T : Set (ℝ × ℝ))) ^ 4 / 144 := by
  classical
  intro n
  induction n with
  | zero =>
    intro T hcard _
    have hT0 : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    apply momDet_le_of_null
    rw [hT0, Finset.coe_empty, convexHull_empty, measure_empty]
  | succ n ih =>
    intro T hcard hT
    by_cases hred : ∃ P ∈ T, P ∈ convexHull ℝ ((T.erase P : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))
    · obtain ⟨P, hP, hPc⟩ := hred
      obtain ⟨T₂, hT₂, hcard₂, hhull⟩ := exists_smaller_of_mem hT hP hPc
      rw [← hhull]
      exact ih T₂ (by omega) hT₂
    push Not at hred
    by_cases hdeg : ∀ P ∈ T, ∀ Q ∈ T, det2 P Q = 0
    · exact momDet_le_of_null (volume_convexHull_eq_zero hdeg)
    push Not at hdeg
    obtain ⟨B, hB, Q₀, hQ₀, hdet⟩ := hdeg
    obtain ⟨A, C, hcfg⟩ := exists_config hT hred hB hQ₀ hdet
    have hmem : ∀ {P : ℝ × ℝ}, P ∈ (T.erase B).erase (-B) ↔ P ≠ -B ∧ P ≠ B ∧ P ∈ T := by
      intro P; rw [Finset.mem_erase, Finset.mem_erase]
    have hB0 : B ≠ -B := by
      intro h
      apply hdet
      have hB0 : B = 0 := by
        have h2 : (2 : ℝ) • B = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel B
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [hB0]; simp [det2]
    have hTeq : (T : Set (ℝ × ℝ)) =
        insert B (insert (-B) (((T.erase B).erase (-B) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))) := by
      ext x
      simp only [mem_insert_iff, Finset.mem_coe, hmem]
      constructor
      · intro hx
        by_cases h1 : x = B
        · left; exact h1
        · by_cases h2 : x = -B
          · right; left; exact h2
          · right; right; exact ⟨h2, h1, hx⟩
      · rintro (rfl | rfl | ⟨_, _, hx⟩)
        exacts [hB, hT _ hB, hx]
    have hcardT : ((T.erase B).erase (-B)).card + 2 = T.card := by
      have h1 : ((T.erase B).erase (-B)).card + 1 = (T.erase B).card :=
        Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨fun h => hB0 h.symm, hT B hB⟩)
      have h2 : (T.erase B).card + 1 = T.card := Finset.card_erase_add_one hB
      omega
    by_cases hex : ∃ P ∈ (T.erase B).erase (-B), det2 (C - A) P < det2 (C - A) A
    · -- the vertex motion
      obtain ⟨t, hct, hmom, hvol, Q, hQ, P, hP, hPQ, hseg⟩ := hcfg.exists_move hex
      have hT₁symm : ∀ R ∈ insert (B + t • (C - A)) (insert (-(B + t • (C - A)))
          ((T.erase B).erase (-B))), -R ∈ insert (B + t • (C - A))
            (insert (-(B + t • (C - A))) ((T.erase B).erase (-B))) := by
        intro R hR
        rw [Finset.mem_insert, Finset.mem_insert] at hR ⊢
        rcases hR with rfl | rfl | hR
        · right; left; rfl
        · left; exact neg_neg _
        · right; right; exact hct.symm R hR
      have hcard₁ : (insert (B + t • (C - A)) (insert (-(B + t • (C - A)))
          ((T.erase B).erase (-B)))).card ≤ T.card := by
        have h1 := Finset.card_insert_le (B + t • (C - A))
          (insert (-(B + t • (C - A))) ((T.erase B).erase (-B)))
        have h2 := Finset.card_insert_le (-(B + t • (C - A))) ((T.erase B).erase (-B))
        omega
      have hQ₁ : Q ∈ insert (B + t • (C - A)) (insert (-(B + t • (C - A)))
          ((T.erase B).erase (-B))) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hQ)
      have hBtQ : B + t • (C - A) ≠ Q := by
        rintro rfl
        exact absurd (hct.below _ hQ) (not_le.mpr hct.apex)
      have hQc : Q ∈ convexHull ℝ (((insert (B + t • (C - A)) (insert (-(B + t • (C - A)))
          ((T.erase B).erase (-B)))).erase Q : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
        refine segment_subset_convexHull ?_ ?_ hseg
        · exact Finset.mem_erase.mpr ⟨hPQ,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hP)⟩
        · exact Finset.mem_erase.mpr ⟨hBtQ, Finset.mem_insert_self _ _⟩
      obtain ⟨T₂, hT₂, hcard₂, hhull⟩ := exists_smaller_of_mem hT₁symm hQ₁ hQc
      have hih := ih T₂ (by omega) hT₂
      rw [hhull, Finset.coe_insert, Finset.coe_insert] at hih
      rw [hTeq]
      change momDet (hullT _ (B + t • (C - A))) ≤
        volume.real (hullT _ (B + t • (C - A))) ^ 4 / 144 at hih
      change momDet (hullT _ B) ≤ volume.real (hullT _ B) ^ 4 / 144
      rw [hvol] at hih
      exact hmom.trans hih
    · -- the parallelogram
      push Not at hex
      have hlevel : ∀ P ∈ (T.erase B).erase (-B), det2 (C - A) P = det2 (C - A) A :=
        fun P hP => le_antisymm (hcfg.below P hP) (hex P hP)
      have hAC : ∀ P ∈ (T.erase B).erase (-B), P = A ∨ P = C := by
        intro P hP
        by_contra hne
        push Not at hne
        have hseg := mem_segment_of_level hcfg.apex (hcfg.subset_region hP) (hlevel P hP)
        apply hred P (hmem.mp hP).2.2
        refine segment_subset_convexHull ?_ ?_ hseg
        · exact Finset.mem_erase.mpr ⟨hne.1.symm, (hmem.mp hcfg.memA).2.2⟩
        · exact Finset.mem_erase.mpr ⟨hne.2.symm, (hmem.mp hcfg.memC).2.2⟩
      have hCA : C ≠ A := fun h => hcfg.ne (sub_eq_zero.mpr h)
      have hCneg : C = -A := by
        rcases hAC _ (hcfg.symm A hcfg.memA) with h | h
        · -- `-A = A`, so `A = 0`
          exfalso
          have hA0 : A = 0 := by
            have h2 : (2 : ℝ) • A = 0 := by
              rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel A
            exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
          rcases hAC _ (hcfg.symm C hcfg.memC) with h' | h'
          · apply hCA
            rw [hA0] at h' ⊢
            exact neg_eq_zero.mp h'
          · apply hCA
            have h2 : (2 : ℝ) • C = 0 := by
              rw [two_smul]; nth_rewrite 1 [← h']; exact neg_add_cancel C
            rw [hA0]
            exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
        · exact h.symm
      have hT'eq : (((T.erase B).erase (-B) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) = {A, -A} := by
        ext x
        simp only [Finset.mem_coe, mem_insert_iff, mem_singleton_iff]
        constructor
        · intro hx
          rcases hAC x hx with h | h
          · left; exact h
          · right; rw [h, hCneg]
        · rintro (rfl | rfl)
          · exact hcfg.memA
          · exact hcfg.symm _ hcfg.memA
      have hset : (T : Set (ℝ × ℝ)) = {A, -A, B, -B} := by
        rw [hTeq, hT'eq]
        ext x
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      have hABdet : det2 A B ≠ 0 := by
        have h1 := hcfg.apex
        rw [hCneg] at h1
        simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at h1
        simp only [det2]
        intro h0
        nlinarith
      rw [hset]
      exact (momDet_parallelogram hABdet).le

end BNT.Meckes
