/-
# The vertex motion (Section 8.3)

In a configuration `BNT.Meckes.Config T' A C B`, the vertex `B` is moved parallel to the line
`AC`, to `B + t (C - A)`, and `-B` symmetrically. As long as the configuration persists, the
polygon `conv (T' ∪ {±(B + t (C - A))})` keeps its area, and the determinant of its second
moments is a quadratic polynomial of `t` with nonnegative leading coefficient. The motion stops,
in each direction, when `A` or `C` falls on a segment between the moving vertex and another point
of `T'`. Hence at one of the two ends the determinant is at least its original value, while one
of the points `A`, `C` has become redundant.
-/
import BNT.Planar.Meckes.Decomp
import BNT.Planar.Meckes.Moments

open MeasureTheory Set
open scoped Pointwise

namespace BNT.Meckes

/-! ### The shear moving the triangle -/

/-- The shear of the plane fixing the line `det2 w x = c` pointwise and moving every parallel
line along itself. -/
noncomputable def shear (w : ℝ × ℝ) (c τ : ℝ) : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
  affMap (1 - τ * w.1 * w.2) (τ * w.1 ^ 2) (-(τ * w.2 ^ 2)) (1 + τ * w.1 * w.2) (-(τ * c) • w)

theorem shear_apply (w : ℝ × ℝ) (c τ : ℝ) (x : ℝ × ℝ) :
    shear w c τ x = x + (τ * (det2 w x - c)) • w := by
  ext <;> simp [shear, det2] <;> ring

/-- Shears preserve area: the change of variables for integrals over the image of a set. -/
theorem setIntegral_shear_image (w : ℝ × ℝ) (c τ : ℝ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (g : ℝ × ℝ → ℝ) :
    ∫ x in shear w c τ '' S, g x = ∫ x in S, g (x + (τ * (det2 w x - c)) • w) := by
  have hdet : (1 - τ * w.1 * w.2) * (1 + τ * w.1 * w.2) - τ * w.1 ^ 2 * -(τ * w.2 ^ 2) = 1 := by
    ring
  have h := setIntegral_affMap_image (1 - τ * w.1 * w.2) (τ * w.1 ^ 2) (-(τ * w.2 ^ 2))
    (1 + τ * w.1 * w.2) (-(τ * c) • w) (by rw [hdet]; exact one_ne_zero) hS g
  rw [hdet, abs_one, one_mul] at h
  simp only [← shear_apply]
  exact h

/-- The moved triangle is the image of the triangle `ABC` under a shear. -/
theorem triangle_move (A B C : ℝ × ℝ) (hJ : det2 (C - A) B - det2 (C - A) A ≠ 0) (t : ℝ) :
    convexHull ℝ {A, B + t • (C - A), C} =
      shear (C - A) (det2 (C - A) A) (t / (det2 (C - A) B - det2 (C - A) A)) ''
        convexHull ℝ {A, B, C} := by
  have eA : shear (C - A) (det2 (C - A) A) (t / (det2 (C - A) B - det2 (C - A) A)) A = A := by
    rw [shear_apply, sub_self, mul_zero, zero_smul, add_zero]
  have eB : shear (C - A) (det2 (C - A) A) (t / (det2 (C - A) B - det2 (C - A) A)) B =
      B + t • (C - A) := by
    rw [shear_apply, div_mul_cancel₀ _ hJ]
  have eC : shear (C - A) (det2 (C - A) A) (t / (det2 (C - A) B - det2 (C - A) A)) C = C := by
    rw [shear_apply, Config.level_C, sub_self, mul_zero, zero_smul, add_zero]
  rw [AffineMap.image_convexHull, image_insert_eq, image_insert_eq, image_singleton, eA, eB, eC]

/-- The polygon spanned by `T'` and the pair of opposite vertices `±B`. -/
def hullT (T' : Finset (ℝ × ℝ)) (B : ℝ × ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (insert B (insert (-B) (T' : Set (ℝ × ℝ))))

theorem isCompact_hullT (T' : Finset (ℝ × ℝ)) (B : ℝ × ℝ) : IsCompact (hullT T' B) :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) ((T'.finite_toSet.insert _).insert _)

variable {T' : Finset (ℝ × ℝ)} {A C B : ℝ × ℝ}

/-- The integral of an even continuous function over the moved polygon, transported to the
original triangle. -/
theorem Config.integral_hull_move (h : Config T' A C B) {t : ℝ}
    (ht : Config T' A C (B + t • (C - A))) {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (heven : ∀ x, g (-x) = g x) :
    ∫ x in hullT T' (B + t • (C - A)), g x =
      (∫ x in convexHull ℝ (T' : Set (ℝ × ℝ)), g x) +
        2 * ∫ x in convexHull ℝ {A, B, C},
          g (x + (t / (det2 (C - A) B - det2 (C - A) A) *
            (det2 (C - A) x - det2 (C - A) A)) • (C - A)) := by
  have hJ : det2 (C - A) B - det2 (C - A) A ≠ 0 := (sub_pos.mpr h.apex).ne'
  have hΔcpt : IsCompact (convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
  rw [hullT, ht.integral_hull hg heven, triangle_move A B C hJ t,
    setIntegral_shear_image _ _ _ hΔcpt.measurableSet g]

/-! ### The determinant along the motion -/

/-- If the integrals of even functions over a family of sets `S_t` are obtained from a fixed
set `K'` and a triangle `Δ` sheared parallel to `w`, then the determinant of second moments of
`S_t` is a quadratic polynomial of `t` with nonnegative leading coefficient, and the area of `S_t`
is constant. -/
theorem exists_quadratic {K' Δ : Set (ℝ × ℝ)} (hΔ : IsCompact Δ) (w n : ℝ × ℝ) (c J : ℝ) :
    ∃ a b₀ b₁ c₀ c₁ c₂ : ℝ, b₁ ^ 2 ≤ a * c₂ ∧ ∀ (t : ℝ) (S : Set (ℝ × ℝ)), IsCompact S →
      (∀ g : ℝ × ℝ → ℝ, Continuous g → (∀ x, g (-x) = g x) →
        ∫ x in S, g x = (∫ x in K', g x) +
          2 * ∫ x in Δ, g (x + (t / J * (det2 w x - c)) • w)) →
      det2 w n ^ 2 * momDet S = a * (c₀ + c₁ * t + c₂ * t ^ 2) - (b₀ + b₁ * t) ^ 2 ∧
        volume.real S = volume.real K' + 2 * volume.real Δ := by
  have hβ : Continuous fun x => (det2 w x - c) / J :=
    ((continuous_det2 w).sub continuous_const).div_const J
  refine ⟨(∫ x in K', det2 w x ^ 2) + 2 * ∫ x in Δ, det2 w x ^ 2,
    (∫ x in K', det2 w x * det2 n x) + 2 * ∫ x in Δ, det2 w x * det2 n x,
    2 * det2 n w * ∫ x in Δ, det2 w x * ((det2 w x - c) / J),
    (∫ x in K', det2 n x ^ 2) + 2 * ∫ x in Δ, det2 n x ^ 2,
    4 * det2 n w * ∫ x in Δ, det2 n x * ((det2 w x - c) / J),
    2 * det2 n w ^ 2 * ∫ x in Δ, ((det2 w x - c) / J) ^ 2, ?_, ?_⟩
  · have hcs := integral_mul_sq_le hΔ (continuous_det2 w) hβ
    have h1 : 0 ≤ ∫ x in K', det2 w x ^ 2 := integral_nonneg fun x => sq_nonneg _
    have h2 : 0 ≤ ∫ x in Δ, ((det2 w x - c) / J) ^ 2 := integral_nonneg fun x => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg (det2 n w)),
      mul_nonneg (mul_nonneg (sq_nonneg (det2 n w)) h1) h2]
  · intro t S hS hint
    have hpw : ∀ (x : ℝ × ℝ) (s : ℝ), det2 w (x + s • w) = det2 w x := by
      intro x s; rw [det2_add_right, det2_smul_right, det2_self]; ring
    have hrw : ∀ (x : ℝ × ℝ) (s : ℝ), det2 n (x + s • w) = det2 n x + s * det2 n w := by
      intro x s; rw [det2_add_right, det2_smul_right]
    have e1 := hint (fun x => det2 w x ^ 2) ((continuous_det2 w).pow 2)
      (fun x => by simp only [det2_neg_right]; ring)
    have e2 := hint (fun x => det2 w x * det2 n x) ((continuous_det2 w).mul (continuous_det2 n))
      (fun x => by simp only [det2_neg_right]; ring)
    have e3 := hint (fun x => det2 n x ^ 2) ((continuous_det2 n).pow 2)
      (fun x => by simp only [det2_neg_right]; ring)
    have e0 := hint (fun _ => 1) continuous_const (fun _ => rfl)
    simp only [hpw, hrw] at e1 e2 e3
    have ipr : IntegrableOn (fun x => det2 w x * det2 n x) Δ :=
      integrableOn_of_continuous hΔ ((continuous_det2 w).mul (continuous_det2 n))
    have ipβ : IntegrableOn (fun x => det2 w x * ((det2 w x - c) / J)) Δ :=
      integrableOn_of_continuous hΔ ((continuous_det2 w).mul hβ)
    have irr : IntegrableOn (fun x => det2 n x ^ 2) Δ :=
      integrableOn_of_continuous hΔ ((continuous_det2 n).pow 2)
    have irβ : IntegrableOn (fun x => det2 n x * ((det2 w x - c) / J)) Δ :=
      integrableOn_of_continuous hΔ ((continuous_det2 n).mul hβ)
    have iββ : IntegrableOn (fun x => ((det2 w x - c) / J) ^ 2) Δ :=
      integrableOn_of_continuous hΔ (hβ.pow 2)
    have e2' : ∫ x in Δ, det2 w x * (det2 n x + t / J * (det2 w x - c) * det2 n w) =
        (∫ x in Δ, det2 w x * det2 n x) +
          t * det2 n w * ∫ x in Δ, det2 w x * ((det2 w x - c) / J) := by
      have e : ∀ x, det2 w x * (det2 n x + t / J * (det2 w x - c) * det2 n w) =
          1 * (det2 w x * det2 n x) + t * det2 n w * (det2 w x * ((det2 w x - c) / J)) := by
        intro x; ring
      simp only [e]
      rw [integral_lin2 ipr ipβ]
      ring
    have e3' : ∫ x in Δ, (det2 n x + t / J * (det2 w x - c) * det2 n w) ^ 2 =
        (∫ x in Δ, det2 n x ^ 2) +
          2 * t * det2 n w * (∫ x in Δ, det2 n x * ((det2 w x - c) / J)) +
          t ^ 2 * det2 n w ^ 2 * ∫ x in Δ, ((det2 w x - c) / J) ^ 2 := by
      have e : ∀ x, (det2 n x + t / J * (det2 w x - c) * det2 n w) ^ 2 =
          1 * det2 n x ^ 2 + 2 * t * det2 n w * (det2 n x * ((det2 w x - c) / J)) +
            t ^ 2 * det2 n w ^ 2 * ((det2 w x - c) / J) ^ 2 := by
        intro x; ring
      simp only [e]
      rw [integral_lin3 irr irβ iββ]
      ring
    have key := det_mom_eq hS w n
    rw [e1, e2, e3, e2', e3'] at key
    refine ⟨?_, ?_⟩
    · rw [← key]; ring
    · simpa [setIntegral_const] using e0

/-- A quadratic polynomial with nonnegative leading coefficient is, at `0`, at most its value at
one of two points on either side of `0`. -/
theorem quad_endpoint {a b₀ b₁ c₀ c₁ c₂ t₁ t₂ : ℝ} (h : b₁ ^ 2 ≤ a * c₂) (h₁ : t₁ ≤ 0)
    (h₂ : 0 ≤ t₂) :
    a * (c₀ + c₁ * 0 + c₂ * 0 ^ 2) - (b₀ + b₁ * 0) ^ 2 ≤
        a * (c₀ + c₁ * t₁ + c₂ * t₁ ^ 2) - (b₀ + b₁ * t₁) ^ 2 ∨
      a * (c₀ + c₁ * 0 + c₂ * 0 ^ 2) - (b₀ + b₁ * 0) ^ 2 ≤
        a * (c₀ + c₁ * t₂ + c₂ * t₂ ^ 2) - (b₀ + b₁ * t₂) ^ 2 := by
  rcases le_total 0 (a * c₁ - 2 * b₀ * b₁) with hl | hl
  · right
    nlinarith [mul_nonneg h₂ hl, mul_nonneg (sq_nonneg t₂) (sub_nonneg.mpr h)]
  · left
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h₁ hl, mul_nonneg (sq_nonneg t₁) (sub_nonneg.mpr h)]

/-! ### The ends of the motion -/

theorem det2_move_A (A B C P : ℝ × ℝ) (t : ℝ) :
    det2 (A - (B + t • (C - A))) (P - (B + t • (C - A))) =
      det2 (A - B) (P - B) + t * (det2 (C - A) A - det2 (C - A) P) := by
  simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

theorem det2_move_C (A B C P : ℝ × ℝ) (t : ℝ) :
    det2 (P - (B + t • (C - A))) (C - (B + t • (C - A))) =
      det2 (P - B) (C - B) - t * (det2 (C - A) A - det2 (C - A) P) := by
  simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

/-- The configuration persists as long as the wedge at the moving vertex contains `T'`. -/
theorem Config.move (h : Config T' A C B) {t : ℝ}
    (hA : ∀ P ∈ T', 0 ≤ det2 (A - B) (P - B) + t * (det2 (C - A) A - det2 (C - A) P))
    (hC : ∀ P ∈ T', 0 ≤ det2 (P - B) (C - B) - t * (det2 (C - A) A - det2 (C - A) P)) :
    Config T' A C (B + t • (C - A)) where
  symm := h.symm
  memA := h.memA
  memC := h.memC
  below := h.below
  apex := by
    rw [det2_add_right, det2_smul_right, det2_self, mul_zero, add_zero]; exact h.apex
  wedgeA := fun P hP => by rw [det2_move_A]; exact hA P hP
  wedgeC := fun P hP => by rw [det2_move_C]; exact hC P hP

/-- Three collinear points ordered by a linear functional. -/
theorem mem_segment_of_collinear {w P Q R : ℝ × ℝ} (hdet : det2 (P - R) (Q - R) = 0)
    (h1 : det2 w P < det2 w Q) (h2 : det2 w Q < det2 w R) : Q ∈ segment ℝ P R := by
  have hpos : 0 < det2 w R - det2 w P := by linarith
  have hne := hpos.ne'
  refine ⟨(det2 w R - det2 w Q) / (det2 w R - det2 w P),
    (det2 w Q - det2 w P) / (det2 w R - det2 w P), div_nonneg (by linarith) hpos.le,
    div_nonneg (by linarith) hpos.le, ?_, ?_⟩
  · field_simp
    ring
  · simp only [det2, Prod.fst_sub, Prod.snd_sub] at hdet
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      simp only [det2]
      linear_combination (-w.1) * hdet
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      simp only [det2]
      linear_combination (-w.2) * hdet

/-- The end of the motion towards `C`: the point `C` falls on a segment between the moving vertex
and another point of `T'`. -/
theorem Config.exists_upper (h : Config T' A C B)
    (hex : ∃ P ∈ T', det2 (C - A) P < det2 (C - A) A) :
    ∃ t : ℝ, 0 ≤ t ∧ Config T' A C (B + t • (C - A)) ∧
      ∃ P ∈ T', P ≠ C ∧ C ∈ segment ℝ P (B + t • (C - A)) := by
  classical
  have hFne : (T'.filter fun P => det2 (C - A) P < det2 (C - A) A).Nonempty := by
    obtain ⟨P, hP, hlt⟩ := hex
    exact ⟨P, Finset.mem_filter.mpr ⟨hP, hlt⟩⟩
  obtain ⟨P₀, hP₀, hmin⟩ := Finset.exists_min_image _
    (fun P => det2 (P - B) (C - B) / (det2 (C - A) A - det2 (C - A) P)) hFne
  obtain ⟨hP₀T, hP₀lt⟩ := Finset.mem_filter.mp hP₀
  have hδ₀ : 0 < det2 (C - A) A - det2 (C - A) P₀ := sub_pos.mpr hP₀lt
  have ht0 : 0 ≤ det2 (P₀ - B) (C - B) / (det2 (C - A) A - det2 (C - A) P₀) :=
    div_nonneg (h.wedgeC P₀ hP₀T) hδ₀.le
  have hcfg : Config T' A C
      (B + (det2 (P₀ - B) (C - B) / (det2 (C - A) A - det2 (C - A) P₀)) • (C - A)) := by
    apply h.move
    · intro P hP
      exact add_nonneg (h.wedgeA P hP) (mul_nonneg ht0 (sub_nonneg.mpr (h.below P hP)))
    · intro P hP
      rcases (h.below P hP).lt_or_eq with hlt | heq
      · have hδ : 0 < det2 (C - A) A - det2 (C - A) P := sub_pos.mpr hlt
        have := hmin P (Finset.mem_filter.mpr ⟨hP, hlt⟩)
        rw [le_div_iff₀ hδ] at this
        linarith
      · rw [heq, sub_self, mul_zero, sub_zero]; exact h.wedgeC P hP
  refine ⟨_, ht0, hcfg, P₀, hP₀T, ?_, ?_⟩
  · intro hPC
    rw [hPC, Config.level_C] at hP₀lt
    exact lt_irrefl _ hP₀lt
  · refine mem_segment_of_collinear (w := C - A) ?_ (by rw [Config.level_C]; exact hP₀lt)
      (by rw [Config.level_C]; exact hcfg.apex)
    rw [det2_move_C, div_mul_cancel₀ _ hδ₀.ne', sub_self]

/-- The end of the motion towards `A`: the point `A` falls on a segment between the moving vertex
and another point of `T'`. -/
theorem Config.exists_lower (h : Config T' A C B)
    (hex : ∃ P ∈ T', det2 (C - A) P < det2 (C - A) A) :
    ∃ t : ℝ, t ≤ 0 ∧ Config T' A C (B + t • (C - A)) ∧
      ∃ P ∈ T', P ≠ A ∧ A ∈ segment ℝ P (B + t • (C - A)) := by
  classical
  have hFne : (T'.filter fun P => det2 (C - A) P < det2 (C - A) A).Nonempty := by
    obtain ⟨P, hP, hlt⟩ := hex
    exact ⟨P, Finset.mem_filter.mpr ⟨hP, hlt⟩⟩
  obtain ⟨P₀, hP₀, hmin⟩ := Finset.exists_min_image _
    (fun P => det2 (A - B) (P - B) / (det2 (C - A) A - det2 (C - A) P)) hFne
  obtain ⟨hP₀T, hP₀lt⟩ := Finset.mem_filter.mp hP₀
  have hδ₀ : 0 < det2 (C - A) A - det2 (C - A) P₀ := sub_pos.mpr hP₀lt
  have ht0 : 0 ≤ det2 (A - B) (P₀ - B) / (det2 (C - A) A - det2 (C - A) P₀) :=
    div_nonneg (h.wedgeA P₀ hP₀T) hδ₀.le
  have hcfg : Config T' A C
      (B + (-(det2 (A - B) (P₀ - B) / (det2 (C - A) A - det2 (C - A) P₀))) • (C - A)) := by
    apply h.move
    · intro P hP
      rcases (h.below P hP).lt_or_eq with hlt | heq
      · have hδ : 0 < det2 (C - A) A - det2 (C - A) P := sub_pos.mpr hlt
        have := hmin P (Finset.mem_filter.mpr ⟨hP, hlt⟩)
        rw [le_div_iff₀ hδ] at this
        linarith
      · rw [heq, sub_self, mul_zero, add_zero]; exact h.wedgeA P hP
    · intro P hP
      have := mul_nonneg ht0 (sub_nonneg.mpr (h.below P hP))
      have := h.wedgeC P hP
      linarith
  refine ⟨_, neg_nonpos.mpr ht0, hcfg, P₀, hP₀T, ?_, ?_⟩
  · intro hPA
    rw [hPA] at hP₀lt
    exact lt_irrefl _ hP₀lt
  · refine mem_segment_of_collinear (w := C - A) ?_ hP₀lt hcfg.apex
    rw [det2_swap, det2_move_A, neg_mul, div_mul_cancel₀ _ hδ₀.ne']
    ring

/-- **The vertex motion.** In a configuration where `T'` is not contained in the line `AC`, the
vertex `B` can be moved parallel to `AC` to a position where the configuration persists, the area
is the same, the determinant of second moments has not decreased, and one of the points `A`, `C`
lies on a segment between the moved vertex and another point of `T'`. -/
theorem Config.exists_move (h : Config T' A C B)
    (hex : ∃ P ∈ T', det2 (C - A) P < det2 (C - A) A) :
    ∃ t : ℝ, Config T' A C (B + t • (C - A)) ∧
      momDet (hullT T' B) ≤ momDet (hullT T' (B + t • (C - A))) ∧
      volume.real (hullT T' (B + t • (C - A))) = volume.real (hullT T' B) ∧
      ∃ Q ∈ T', ∃ P ∈ T', P ≠ Q ∧ Q ∈ segment ℝ P (B + t • (C - A)) := by
  have hΔcpt : IsCompact (convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) (by simp)
  obtain ⟨a, b₀, b₁, c₀, c₁, c₂, hlead, hquad⟩ :=
    exists_quadratic (K' := convexHull ℝ (T' : Set (ℝ × ℝ))) hΔcpt (C - A) (B - A)
      (det2 (C - A) A) (det2 (C - A) B - det2 (C - A) A)
  have hform : ∀ t : ℝ, Config T' A C (B + t • (C - A)) →
      det2 (C - A) (B - A) ^ 2 * momDet (hullT T' (B + t • (C - A))) =
          a * (c₀ + c₁ * t + c₂ * t ^ 2) - (b₀ + b₁ * t) ^ 2 ∧
        volume.real (hullT T' (B + t • (C - A))) =
          volume.real (convexHull ℝ (T' : Set (ℝ × ℝ))) +
            2 * volume.real (convexHull ℝ ({A, B, C} : Set (ℝ × ℝ))) :=
    fun t ht => hquad t _ (isCompact_hullT _ _) fun g hg heven => h.integral_hull_move ht hg heven
  have hB0 : B + (0 : ℝ) • (C - A) = B := by rw [zero_smul, add_zero]
  have h0 := hform 0 (by rw [hB0]; exact h)
  rw [hB0] at h0
  obtain ⟨t₁, ht₁, hc₁, P₁, hP₁, hne₁, hseg₁⟩ := h.exists_lower hex
  obtain ⟨t₂, ht₂, hc₂, P₂, hP₂, hne₂, hseg₂⟩ := h.exists_upper hex
  have hκ : 0 < det2 (C - A) (B - A) ^ 2 := by
    have : det2 (C - A) (B - A) = det2 (C - A) B - det2 (C - A) A := det2_sub_right _ _ _
    rw [this]
    exact pow_pos (sub_pos.mpr h.apex) 2
  rcases quad_endpoint (b₀ := b₀) (c₀ := c₀) (c₁ := c₁) hlead ht₁ ht₂ with hle | hle
  · refine ⟨t₁, hc₁, ?_, ?_, A, h.memA, P₁, hP₁, hne₁, hseg₁⟩
    · rw [← h0.1, ← (hform t₁ hc₁).1] at hle
      exact le_of_mul_le_mul_left hle hκ
    · rw [(hform t₁ hc₁).2, h0.2]
  · refine ⟨t₂, hc₂, ?_, ?_, C, h.memC, P₂, hP₂, hne₂, hseg₂⟩
    · rw [← h0.1, ← (hform t₂ hc₂).1] at hle
      exact le_of_mul_le_mul_left hle hκ
    · rw [(hform t₂ hc₂).2, h0.2]

end BNT.Meckes
