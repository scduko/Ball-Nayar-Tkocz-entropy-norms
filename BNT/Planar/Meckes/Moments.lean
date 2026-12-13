/-
# The determinant of second moments of a planar set (Section 8.3)

For a set `S` of the plane, `momDet S = (∫_S x²)(∫_S y²) - (∫_S x y)²`. We record its behaviour
under linear maps (`momDet (L S) = (det L)⁴ momDet S`), the invariant formula in terms of two
arbitrary linear functionals, the Cauchy–Schwarz inequality for integrals over compact sets, and
the value for parallelograms: `momDet P = |P|⁴ / 144`.
-/
import BNT.Planar.Meckes.Plane

open MeasureTheory Set
open scoped Pointwise

namespace BNT.Meckes

/-- The determinant of the matrix of second moments of Lebesgue measure on `S`. -/
noncomputable def momDet (S : Set (ℝ × ℝ)) : ℝ :=
  (∫ x in S, x.1 ^ 2) * (∫ x in S, x.2 ^ 2) - (∫ x in S, x.1 * x.2) ^ 2

/-- Continuous integrands (in particular polynomials) are integrable on compact sets. -/
theorem integrableOn_of_continuous {S : Set (ℝ × ℝ)} (hS : IsCompact S) {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) : IntegrableOn g S :=
  hg.continuousOn.integrableOn_compact hS

/-- Linearity of the integral for a combination of three functions. -/
theorem integral_lin3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (a b c : ℝ) :
    ∫ x, a * f x + b * g x + c * h x ∂μ = a * ∫ x, f x ∂μ + b * ∫ x, g x ∂μ + c * ∫ x, h x ∂μ := by
  rw [integral_add (show Integrable (fun x => a * f x + b * g x) μ from
      (hf.const_mul a).add (hg.const_mul b)) (hh.const_mul c),
    integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- Linearity of the integral for a combination of two functions. -/
theorem integral_lin2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (a b : ℝ) :
    ∫ x, a * f x + b * g x ∂μ = a * ∫ x, f x ∂μ + b * ∫ x, g x ∂μ := by
  rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]

theorem integral_det2_mul {S : Set (ℝ × ℝ)} (hS : IsCompact S) (u v : ℝ × ℝ) :
    ∫ x in S, det2 u x * det2 v x =
      u.1 * v.1 * (∫ x in S, x.2 ^ 2) - (u.1 * v.2 + u.2 * v.1) * (∫ x in S, x.1 * x.2) +
        u.2 * v.2 * ∫ x in S, x.1 ^ 2 := by
  have i20 : IntegrableOn (fun x : ℝ × ℝ => x.1 ^ 2) S :=
    integrableOn_of_continuous hS (by fun_prop)
  have i11 : IntegrableOn (fun x : ℝ × ℝ => x.1 * x.2) S :=
    integrableOn_of_continuous hS (by fun_prop)
  have i02 : IntegrableOn (fun x : ℝ × ℝ => x.2 ^ 2) S :=
    integrableOn_of_continuous hS (by fun_prop)
  have e : ∀ x : ℝ × ℝ, det2 u x * det2 v x =
      u.1 * v.1 * x.2 ^ 2 + -(u.1 * v.2 + u.2 * v.1) * (x.1 * x.2) + u.2 * v.2 * x.1 ^ 2 := by
    intro x; simp only [det2]; ring
  simp only [e]
  rw [integral_lin3 i02 i11 i20]
  ring

/-- The determinant of second moments in terms of two arbitrary linear functionals. -/
theorem det_mom_eq {S : Set (ℝ × ℝ)} (hS : IsCompact S) (u v : ℝ × ℝ) :
    (∫ x in S, det2 u x ^ 2) * (∫ x in S, det2 v x ^ 2) - (∫ x in S, det2 u x * det2 v x) ^ 2 =
      det2 u v ^ 2 * momDet S := by
  have e1 : ∫ x in S, det2 u x ^ 2 = ∫ x in S, det2 u x * det2 u x := by
    congr 1; ext x; ring
  have e2 : ∫ x in S, det2 v x ^ 2 = ∫ x in S, det2 v x * det2 v x := by
    congr 1; ext x; ring
  rw [e1, e2, integral_det2_mul hS, integral_det2_mul hS, integral_det2_mul hS, momDet]
  simp only [det2]
  ring

/-- The Cauchy–Schwarz inequality for continuous functions on a compact set. -/
theorem integral_mul_sq_le {S : Set (ℝ × ℝ)} (hS : IsCompact S) {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in S, f x * g x) ^ 2 ≤ (∫ x in S, f x ^ 2) * ∫ x in S, g x ^ 2 := by
  have iff : IntegrableOn (fun x => f x ^ 2) S := integrableOn_of_continuous hS (by fun_prop)
  have ifg : IntegrableOn (fun x => f x * g x) S := integrableOn_of_continuous hS (by fun_prop)
  have igg : IntegrableOn (fun x => g x ^ 2) S := integrableOn_of_continuous hS (by fun_prop)
  have key : ∀ s : ℝ, 0 ≤ (∫ x in S, f x ^ 2) * (s * s) + (2 * ∫ x in S, f x * g x) * s +
      ∫ x in S, g x ^ 2 := by
    intro s
    have h0 : 0 ≤ ∫ x in S, (s * f x + g x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (s * f x + g x) ^ 2 = s * s * f x ^ 2 + 2 * s * (f x * g x) + g x ^ 2 := by
      intro x; ring
    have e' : ∀ x, s * s * f x ^ 2 + 2 * s * (f x * g x) + g x ^ 2 =
        s * s * f x ^ 2 + 2 * s * (f x * g x) + 1 * g x ^ 2 := by
      intro x; ring
    simp only [e, e'] at h0
    rw [integral_lin3 iff ifg igg] at h0
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

/-- The moments of a linear image. -/
theorem momDet_image {a b c d : ℝ} (hdet : a * d - b * c ≠ 0) {S : Set (ℝ × ℝ)}
    (hS : IsCompact S) : momDet (affMap a b c d 0 '' S) = (a * d - b * c) ^ 4 * momDet S := by
  have h1 : ∀ x : ℝ × ℝ, (affMap a b c d 0 x).1 = det2 (b, -a) x := by
    intro x; simp [det2]; ring
  have h2 : ∀ x : ℝ × ℝ, (affMap a b c d 0 x).2 = det2 (d, -c) x := by
    intro x; simp [det2]; ring
  have e20 := setIntegral_affMap_image a b c d 0 hdet hS.measurableSet (fun x => x.1 ^ 2)
  have e11 := setIntegral_affMap_image a b c d 0 hdet hS.measurableSet (fun x => x.1 * x.2)
  have e02 := setIntegral_affMap_image a b c d 0 hdet hS.measurableSet (fun x => x.2 ^ 2)
  simp only [h1, h2] at e20 e11 e02
  have key := det_mom_eq hS (b, -a) (d, -c)
  have hd : det2 (b, -a) (d, -c) = a * d - b * c := by simp [det2]; ring
  rw [hd] at key
  rw [momDet, e20, e11, e02]
  have habs : |a * d - b * c| ^ 2 = (a * d - b * c) ^ 2 := sq_abs _
  calc |a * d - b * c| * (∫ x in S, det2 (b, -a) x ^ 2) *
        (|a * d - b * c| * ∫ x in S, det2 (d, -c) x ^ 2) -
        (|a * d - b * c| * ∫ x in S, det2 (b, -a) x * det2 (d, -c) x) ^ 2
      = |a * d - b * c| ^ 2 * ((∫ x in S, det2 (b, -a) x ^ 2) * (∫ x in S, det2 (d, -c) x ^ 2) -
          (∫ x in S, det2 (b, -a) x * det2 (d, -c) x) ^ 2) := by ring
    _ = (a * d - b * c) ^ 4 * momDet S := by rw [key, habs]; ring

/-! ### The square and parallelograms -/

/-- The square `[-1, 1]²`. -/
def square : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

theorem isCompact_square : IsCompact square := isCompact_Icc.prod isCompact_Icc

theorem integral_Icc_one : ∫ _x in Icc (-1 : ℝ) 1, (1 : ℝ) = 2 := by
  rw [setIntegral_const, Measure.real, Real.volume_Icc]
  norm_num

theorem integral_Icc_id : ∫ x in Icc (-1 : ℝ) 1, x = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num), integral_id]
  norm_num

theorem integral_Icc_sq : ∫ x in Icc (-1 : ℝ) 1, x ^ 2 = 2 / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num), integral_pow]
  norm_num

theorem volume_real_square : volume.real square = 4 := by
  have h := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => (1 : ℝ)) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)
  rw [integral_Icc_one] at h
  have h' : ∫ _z in square, (1 : ℝ) = 4 := by
    rw [square, Measure.volume_eq_prod]
    simpa using h.trans (by norm_num)
  rw [setIntegral_const] at h'
  simpa using h'

theorem momDet_square : momDet square = 16 / 9 := by
  have h20 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => x ^ 2) (fun _ : ℝ => (1 : ℝ)) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)
  have h11 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => x) (fun y : ℝ => y) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)
  have h02 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun _ : ℝ => (1 : ℝ)) (fun y : ℝ => y ^ 2) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1)
  rw [integral_Icc_one, integral_Icc_sq] at h20 h02
  rw [integral_Icc_id] at h11
  simp only [mul_one, one_mul] at h20 h02
  rw [momDet, square, Measure.volume_eq_prod, h20, h11, h02]
  norm_num

/-- The square is the convex hull of its vertices. -/
theorem square_eq_convexHull :
    square = convexHull ℝ {((1 : ℝ), (1 : ℝ)), (-1, -1), (1, -1), (-1, 1)} := by
  have h1 : convexHull ℝ ({-1, 1} : Set ℝ) = Icc (-1) 1 := by
    rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  have h2 : ({((1 : ℝ), (1 : ℝ)), (-1, -1), (1, -1), (-1, 1)} : Set (ℝ × ℝ)) =
      ({-1, 1} : Set ℝ) ×ˢ ({-1, 1} : Set ℝ) := by
    ext ⟨x, y⟩
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, mem_prod]
    tauto
  rw [h2, convexHull_prod, h1, square]

/-- **Equality for parallelograms**: `momDet P = |P|⁴ / 144` for the parallelogram with vertices
`±A`, `±B`. -/
theorem momDet_parallelogram {A B : ℝ × ℝ} (hAB : det2 A B ≠ 0) :
    momDet (convexHull ℝ {A, -A, B, -B}) = volume.real (convexHull ℝ {A, -A, B, -B}) ^ 4 / 144 := by
  have himg : convexHull ℝ {A, -A, B, -B} =
      affMap ((A.1 + B.1) / 2) ((A.1 - B.1) / 2) ((A.2 + B.2) / 2) ((A.2 - B.2) / 2) 0 ''
        square := by
    rw [square_eq_convexHull, AffineMap.image_convexHull]
    congr 1
    simp only [image_insert_eq, image_singleton, affMap_apply]
    congr 1
    · ext <;> simp <;> ring
    congr 1
    · ext <;> simp <;> ring
    congr 1
    · ext <;> simp <;> ring
    · congr 1
      ext <;> simp <;> ring
  have hdet : (A.1 + B.1) / 2 * ((A.2 - B.2) / 2) - (A.1 - B.1) / 2 * ((A.2 + B.2) / 2) ≠ 0 := by
    have : (A.1 + B.1) / 2 * ((A.2 - B.2) / 2) - (A.1 - B.1) / 2 * ((A.2 + B.2) / 2) =
        -(det2 A B) / 2 := by simp only [det2]; ring
    rw [this]
    exact div_ne_zero (neg_ne_zero.mpr hAB) two_ne_zero
  rw [himg, momDet_image hdet isCompact_square, momDet_square,
    volume_real_affMap_image _ _ _ _ _ hdet isCompact_square.measurableSet, volume_real_square,
    mul_pow, ← abs_pow, abs_of_nonneg (by positivity)]
  ring

/-- Null sets satisfy the bound trivially. -/
theorem momDet_le_of_null {S : Set (ℝ × ℝ)} (hS : volume S = 0) :
    momDet S ≤ volume.real S ^ 4 / 144 := by
  rw [momDet, setIntegral_measure_zero _ hS, setIntegral_measure_zero _ hS,
    setIntegral_measure_zero _ hS, Measure.real, hS]
  simp

end BNT.Meckes
