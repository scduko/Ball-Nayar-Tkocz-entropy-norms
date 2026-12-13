/-
# Cutting two opposite triangles off a centrally symmetric polygon (Section 8.3)

Let `T'` be a finite centrally symmetric set of the plane, `A, C ∈ T'`, and let `B` be a point
strictly beyond the line `AC`, such that `T'` lies on the closed side of the line `AC` not
containing `B`, and in the closed wedge at `B` spanned by `A` and `C` (`BNT.Meckes.Config`). Then
`conv (T' ∪ {B, -B})` is the union of `conv T'`, the triangle `ABC` and its reflection, and these
three pieces overlap in null sets. Consequently the integral of an even continuous function over
`conv (T' ∪ {B, -B})` is its integral over `conv T'` plus twice its integral over the triangle.
-/
import BNT.Planar.Meckes.Plane

open MeasureTheory Set
open scoped Pointwise

namespace BNT.Meckes

/-- The closed region cut out by the side of the line `AC` not containing `B` and the wedge at
`B` spanned by `A` and `C`. -/
def region (A C B : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {y | det2 (C - A) y ≤ det2 (C - A) A} ∩
    ({y | det2 (A - B) B ≤ det2 (A - B) y} ∩ {y | det2 (C - B) y ≤ det2 (C - B) B})

theorem mem_region {A C B y : ℝ × ℝ} : y ∈ region A C B ↔
    det2 (C - A) y ≤ det2 (C - A) A ∧ 0 ≤ det2 (A - B) (y - B) ∧ 0 ≤ det2 (y - B) (C - B) := by
  have e1 : det2 (A - B) (y - B) = det2 (A - B) y - det2 (A - B) B := det2_sub_right _ _ _
  have e2 : det2 (y - B) (C - B) = det2 (C - B) B - det2 (C - B) y := by
    rw [det2_swap, det2_sub_right]; ring
  change _ ∧ _ ∧ _ ↔ _
  rw [e1, e2, sub_nonneg, sub_nonneg]
  rfl

theorem convex_region (A C B : ℝ × ℝ) : Convex ℝ (region A C B) :=
  (convex_halfSpace_le (isLinearMap_det2 _) _).inter
    ((convex_halfSpace_ge (isLinearMap_det2 _) _).inter
      (convex_halfSpace_le (isLinearMap_det2 _) _))

/-- A segment from the apex `B` to a point of the region crosses the segment `AC`. -/
theorem exists_cross {A C B y : ℝ × ℝ} (hapex : det2 (C - A) A < det2 (C - A) B)
    (hy : y ∈ region A C B) : ∃ y₀ ∈ segment ℝ A C, y₀ ∈ segment ℝ B y := by
  obtain ⟨h1, h2, h3⟩ := mem_region.mp hy
  have hsum : det2 (A - B) (y - B) + det2 (y - B) (C - B) =
      det2 (C - A) B - det2 (C - A) y := by
    simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  have hJpos : 0 < det2 (C - A) B - det2 (C - A) A := sub_pos.mpr hapex
  have hS : det2 (C - A) B - det2 (C - A) A ≤ det2 (A - B) (y - B) + det2 (y - B) (C - B) := by
    rw [hsum]; linarith
  have hSpos : 0 < det2 (A - B) (y - B) + det2 (y - B) (C - B) := lt_of_lt_of_le hJpos hS
  refine ⟨(det2 (y - B) (C - B) / (det2 (A - B) (y - B) + det2 (y - B) (C - B))) • A +
      (det2 (A - B) (y - B) / (det2 (A - B) (y - B) + det2 (y - B) (C - B))) • C,
    ⟨_, _, div_nonneg h3 hSpos.le, div_nonneg h2 hSpos.le, ?_, rfl⟩,
    ⟨1 - (det2 (C - A) B - det2 (C - A) A) / (det2 (A - B) (y - B) + det2 (y - B) (C - B)),
      (det2 (C - A) B - det2 (C - A) A) / (det2 (A - B) (y - B) + det2 (y - B) (C - B)),
      ?_, ?_, ?_, ?_⟩⟩
  · field_simp
    ring
  · rw [sub_nonneg, div_le_one hSpos]; exact hS
  · exact div_nonneg hJpos.le hSpos.le
  · ring
  · have hne := hSpos.ne'
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      simp only [det2, Prod.fst_sub, Prod.snd_sub]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      simp only [det2, Prod.fst_sub, Prod.snd_sub]
      ring

/-- A segment from the apex `B` to a point `y` of the region lying in a convex set `K ∋ A, C`
is covered by the triangle `ABC` and `K`. -/
theorem segment_apex_subset {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) {A C B y : ℝ × ℝ} (hA : A ∈ K)
    (hC : C ∈ K) (hapex : det2 (C - A) A < det2 (C - A) B) (hyK : y ∈ K)
    (hy : y ∈ region A C B) : segment ℝ B y ⊆ convexHull ℝ {A, B, C} ∪ K := by
  obtain ⟨y₀, hy₀, hy₀'⟩ := exists_cross hapex hy
  refine (segment_subset_union hy₀').trans (union_subset_union ?_ ?_)
  · apply (convex_convexHull ℝ _).segment_subset
    · exact subset_convexHull ℝ _ (by simp)
    · exact segment_subset_convexHull (by simp) (by simp) hy₀
  · exact hK.segment_subset (hK.segment_subset hA hC hy₀) hyK

/-- The configuration of the vertex motion: `T'` is a finite centrally symmetric set containing
`A` and `C`, the point `B` lies strictly beyond the line `AC`, and `T'` lies on the other closed
side of the line `AC` and in the closed wedge at `B` spanned by `A` and `C`. -/
structure Config (T' : Finset (ℝ × ℝ)) (A C B : ℝ × ℝ) : Prop where
  symm : ∀ P ∈ T', -P ∈ T'
  memA : A ∈ T'
  memC : C ∈ T'
  below : ∀ P ∈ T', det2 (C - A) P ≤ det2 (C - A) A
  apex : det2 (C - A) A < det2 (C - A) B
  wedgeA : ∀ P ∈ T', 0 ≤ det2 (A - B) (P - B)
  wedgeC : ∀ P ∈ T', 0 ≤ det2 (P - B) (C - B)

namespace Config

variable {T' : Finset (ℝ × ℝ)} {A C B : ℝ × ℝ}

theorem level_nonneg (h : Config T' A C B) : 0 ≤ det2 (C - A) A := by
  have := h.below _ (h.symm A h.memA)
  rw [det2_neg_right] at this
  linarith

theorem level_C (A C : ℝ × ℝ) : det2 (C - A) C = det2 (C - A) A := by
  simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring

theorem ne (h : Config T' A C B) : C - A ≠ 0 := by
  intro h0
  have := h.apex
  rw [h0] at this
  simp [det2] at this

theorem subset_region (h : Config T' A C B) : (T' : Set (ℝ × ℝ)) ⊆ region A C B :=
  fun P hP => mem_region.mpr ⟨h.below P hP, h.wedgeA P hP, h.wedgeC P hP⟩

theorem neg_apex_mem_region (h : Config T' A C B) : -B ∈ region A C B := by
  refine mem_region.mpr ⟨?_, ?_, ?_⟩
  · have := h.apex
    have := h.level_nonneg
    rw [det2_neg_right]
    linarith
  · have := h.wedgeA _ (h.symm A h.memA)
    have e : det2 (A - B) (-B - B) = det2 (A - B) (-A - B) := by
      simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
    rw [e]; exact this
  · have := h.wedgeC _ (h.symm C h.memC)
    have e : det2 (-B - B) (C - B) = det2 (-C - B) (C - B) := by
      simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
    rw [e]; exact this

/-- `conv (T' ∪ {B, -B})` is the union of `conv T'`, the triangle `ABC` and its reflection. -/
theorem hull_eq (h : Config T' A C B) :
    convexHull ℝ (insert B (insert (-B) (T' : Set (ℝ × ℝ)))) =
      convexHull ℝ (T' : Set (ℝ × ℝ)) ∪ convexHull ℝ {A, B, C} ∪ -convexHull ℝ {A, B, C} := by
  have hne : (T' : Set (ℝ × ℝ)).Nonempty := ⟨A, h.memA⟩
  have hK'c : Convex ℝ (convexHull ℝ (T' : Set (ℝ × ℝ))) := convex_convexHull ℝ _
  have hK'R : convexHull ℝ (T' : Set (ℝ × ℝ)) ⊆ region A C B :=
    convexHull_min h.subset_region (convex_region A C B)
  have hK'symm : ∀ x ∈ convexHull ℝ (T' : Set (ℝ × ℝ)), -x ∈ convexHull ℝ (T' : Set (ℝ × ℝ)) :=
    fun x hx => neg_mem_convexHull (fun P hP => h.symm P hP) hx
  have hAK' : A ∈ convexHull ℝ (T' : Set (ℝ × ℝ)) := subset_convexHull ℝ _ h.memA
  have hCK' : C ∈ convexHull ℝ (T' : Set (ℝ × ℝ)) := subset_convexHull ℝ _ h.memC
  -- the hull of `T' ∪ {-B}`
  have hstep1 : convexHull ℝ (insert (-B) (T' : Set (ℝ × ℝ))) ⊆
      convexHull ℝ (T' : Set (ℝ × ℝ)) ∪ -convexHull ℝ {A, B, C} := by
    rw [convexHull_insert hne]
    intro x hx
    obtain ⟨a, ha, z, hz, hxz⟩ := mem_convexJoin.mp hx
    rw [mem_singleton_iff] at ha
    subst ha
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hxz
    have hmem : -(a • -B + b • z) ∈ segment ℝ B (-z) := ⟨a, b, ha, hb, hab, by
      simp only [smul_neg, neg_add, neg_neg]⟩
    rcases segment_apex_subset hK'c hAK' hCK' h.apex (hK'symm z hz) (hK'R (hK'symm z hz)) hmem
      with h1 | h1
    · right; exact Set.mem_neg.mpr h1
    · left; simpa using hK'symm _ h1
  have hstep1R : convexHull ℝ (insert (-B) (T' : Set (ℝ × ℝ))) ⊆ region A C B :=
    convexHull_min (insert_subset h.neg_apex_mem_region h.subset_region) (convex_region A C B)
  apply Subset.antisymm
  · rw [convexHull_insert (insert_nonempty _ _)]
    intro x hx
    obtain ⟨a, ha, y, hy, hxy⟩ := mem_convexJoin.mp hx
    rw [mem_singleton_iff] at ha
    rw [ha] at hxy
    have hAK : A ∈ convexHull ℝ (insert (-B) (T' : Set (ℝ × ℝ))) :=
      subset_convexHull ℝ _ (mem_insert_of_mem _ h.memA)
    have hCK : C ∈ convexHull ℝ (insert (-B) (T' : Set (ℝ × ℝ))) :=
      subset_convexHull ℝ _ (mem_insert_of_mem _ h.memC)
    rcases segment_apex_subset (convex_convexHull ℝ _) hAK hCK h.apex hy (hstep1R hy) hxy
      with h1 | h1
    · left; right; exact h1
    · rcases hstep1 h1 with h2 | h2
      · left; left; exact h2
      · right; exact h2
  · have hsymm : ∀ x ∈ insert B (insert (-B) (T' : Set (ℝ × ℝ))),
        -x ∈ insert B (insert (-B) (T' : Set (ℝ × ℝ))) := by
      intro x hx
      rcases hx with rfl | rfl | hx
      · right; left; rfl
      · left; exact neg_neg _
      · right; right; exact h.symm x hx
    have hΔ : convexHull ℝ {A, B, C} ⊆
        convexHull ℝ (insert B (insert (-B) (T' : Set (ℝ × ℝ)))) := by
      apply convexHull_mono
      intro x hx
      rcases hx with rfl | rfl | rfl
      · right; right; exact h.memA
      · left; rfl
      · right; right; exact h.memC
    refine union_subset (union_subset ?_ hΔ) ?_
    · exact convexHull_mono (fun x hx => by right; right; exact hx)
    · intro x hx
      have := neg_mem_convexHull hsymm (hΔ (Set.mem_neg.mp hx))
      simpa using this

theorem hull_subset_strip (h : Config T' A C B) : convexHull ℝ (T' : Set (ℝ × ℝ)) ⊆
    {y | det2 (C - A) y ≤ det2 (C - A) A} ∩ {y | -det2 (C - A) A ≤ det2 (C - A) y} := by
  refine convexHull_min (fun P hP => ⟨h.below P hP, ?_⟩)
    ((convex_halfSpace_le (isLinearMap_det2 _) _).inter
      (convex_halfSpace_ge (isLinearMap_det2 _) _))
  have := h.below _ (h.symm P hP)
  rw [det2_neg_right] at this
  change -det2 (C - A) A ≤ det2 (C - A) P
  linarith

theorem triangle_subset (h : Config T' A C B) :
    convexHull ℝ {A, B, C} ⊆ {y | det2 (C - A) A ≤ det2 (C - A) y} := by
  refine convexHull_min ?_ (convex_halfSpace_ge (isLinearMap_det2 _) _)
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact le_refl (det2 (C - x) x)
  · exact h.apex.le
  · exact (level_C _ _).ge

/-- The integral of an even continuous function over `conv (T' ∪ {B, -B})`. -/
theorem integral_hull (h : Config T' A C B) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (heven : ∀ x, g (-x) = g x) :
    ∫ x in convexHull ℝ (insert B (insert (-B) (T' : Set (ℝ × ℝ)))), g x =
      (∫ x in convexHull ℝ (T' : Set (ℝ × ℝ)), g x) + 2 * ∫ x in convexHull ℝ {A, B, C}, g x := by
  have hK'cpt : IsCompact (convexHull ℝ (T' : Set (ℝ × ℝ))) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) T'.finite_toSet
  have hΔcpt : IsCompact (convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
  have hnull1 : volume {x : ℝ × ℝ | det2 (C - A) x = det2 (C - A) A} = 0 :=
    volume_det2_eq _ h.ne _
  have hnull2 : volume {x : ℝ × ℝ | det2 (C - A) x = -det2 (C - A) A} = 0 :=
    volume_det2_eq _ h.ne _
  have hnegΔ : -convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) ⊆
      {y | det2 (C - A) y ≤ -det2 (C - A) A} := by
    intro x hx
    have := h.triangle_subset (Set.mem_neg.mp hx)
    change det2 (C - A) A ≤ det2 (C - A) (-x) at this
    rw [det2_neg_right] at this
    change det2 (C - A) x ≤ -det2 (C - A) A
    linarith
  have hd1 : AEDisjoint volume (convexHull ℝ (T' : Set (ℝ × ℝ))) (convexHull ℝ {A, B, C}) := by
    refine measure_mono_null ?_ hnull1
    rintro x ⟨hx1, hx2⟩
    exact le_antisymm (h.hull_subset_strip hx1).1 (h.triangle_subset hx2)
  have hd2 : AEDisjoint volume
      (convexHull ℝ (T' : Set (ℝ × ℝ)) ∪ convexHull ℝ {A, B, C})
      (-convexHull ℝ {A, B, C}) := by
    refine measure_mono_null ?_ (measure_union_null hnull1 hnull2)
    rintro x ⟨hx1 | hx1, hx2⟩
    · right
      exact le_antisymm (hnegΔ hx2) (h.hull_subset_strip hx1).2
    · left
      have h1 : det2 (C - A) A ≤ det2 (C - A) x := h.triangle_subset hx1
      have h2 : det2 (C - A) x ≤ -det2 (C - A) A := hnegΔ hx2
      have h3 := h.level_nonneg
      change det2 (C - A) x = det2 (C - A) A
      linarith
  have hi1 : IntegrableOn g (convexHull ℝ (T' : Set (ℝ × ℝ))) :=
    hg.continuousOn.integrableOn_compact hK'cpt
  have hi2 : IntegrableOn g (convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))) :=
    hg.continuousOn.integrableOn_compact hΔcpt
  have hi3 : IntegrableOn g (-convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))) :=
    hg.continuousOn.integrableOn_compact hΔcpt.neg
  have hneg : ∫ x in -convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)), g x =
      ∫ x in convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)), g x := by
    have himg : affMap (-1) 0 0 (-1) 0 '' convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) =
        -convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := by
      rw [← Set.image_neg_eq_neg]
      apply Set.image_congr
      intro x _
      ext <;> simp
    have := setIntegral_affMap_image (-1) 0 0 (-1) 0 (by norm_num) hΔcpt.measurableSet g
    rw [himg] at this
    rw [this]
    have hfun : ∀ x : ℝ × ℝ, g (affMap (-1) 0 0 (-1) 0 x) = g x := by
      intro x
      rw [← heven x]
      congr 1
      ext <;> simp
    simp only [hfun]
    norm_num
  rw [h.hull_eq, setIntegral_union₀ hd2 hΔcpt.neg.measurableSet.nullMeasurableSet
    (hi1.union hi2) hi3, setIntegral_union₀ hd1 hΔcpt.measurableSet.nullMeasurableSet hi1 hi2,
    hneg]
  ring

end Config

end BNT.Meckes
