/-
# Line sections of the planar marginal of `K_q`

Let `F(z, y) = k_q ((1 - |y|)₊ - (d(z) - |y|)₊)` be the planar marginal of the uniform law on
`K_q`. The density of `Z + t Y` is
`p_t(s) = ∫ F(s - t y, y) dy = k_q (1 - g_t(s))`, `g_t(s) = ∫ (d(s - t y) - |y|)₊ dy`,
and `g_0 = d²`, so that `p_0 = k_q (1 - δ²)` on the support of `Z`.

For `0 ≤ s < 1` and small `t` the second-order Taylor expansion of `δ` at `s` bounds the removed
triangle by a sheared triangle and a quadratic error:
`(d(s - t y) - |y|)₊ ≤ (δ(s) - |y| - t δ'(s) y)₊ + t² Q(s) y² 1_{|y| ≤ 2 δ(s)}`.
Integrating in `y`, the first-order terms cancel and
`p_t(s) ≥ p_0(s) - k_q t² (2 δ² δ'² + (16/3) Q δ³)`.
-/
import BNT.ThreeDim.Planar

open MeasureTheory Real Set

namespace BNT

namespace ThreeDim

/-! ### Two elementary integrals -/

/-- The area of the triangle under `y ↦ (A - |y| - β y)₊`. -/
lemma integral_tent {A β : ℝ} (hA : 0 ≤ A) (hβ : |β| < 1) :
    Integrable (fun y : ℝ => max 0 (A - |y| - β * y)) ∧
      ∫ y, max 0 (A - |y| - β * y) = A ^ 2 / (1 - β ^ 2) := by
  obtain ⟨hβ1, hβ2⟩ := abs_lt.1 hβ
  have h1 : 0 < 1 + β := by linarith
  have h2 : 0 < 1 - β := by linarith
  set a := A / (1 + β) with ha
  set b := A / (1 - β) with hb
  have ha0 : 0 ≤ a := div_nonneg hA h1.le
  have hb0 : 0 ≤ b := div_nonneg hA h2.le
  have key : (fun y : ℝ => max 0 (A - |y| - β * y)) = fun y =>
      (Ioc 0 a).indicator (fun y => A - (1 + β) * y) y +
        (Ioc (-b) 0).indicator (fun y => A + (1 - β) * y) y := by
    funext y
    rcases lt_or_ge 0 y with hy | hy
    · have e2 : y ∉ Ioc (-b) 0 := fun h => by linarith [h.2]
      rw [indicator_of_notMem e2, add_zero, abs_of_pos hy]
      by_cases hya : y ≤ a
      · rw [indicator_of_mem (show y ∈ Ioc 0 a from ⟨hy, hya⟩)]
        have : y * (1 + β) ≤ A := by rwa [ha, le_div_iff₀ h1] at hya
        rw [max_eq_right (by linarith)]
        ring
      · rw [indicator_of_notMem (fun h : y ∈ Ioc 0 a => hya h.2)]
        have : A < y * (1 + β) := by rwa [not_le, ha, div_lt_iff₀ h1] at hya
        rw [max_eq_left (by linarith)]
    · have e1 : y ∉ Ioc 0 a := fun h => by linarith [h.1]
      rw [indicator_of_notMem e1, zero_add, abs_of_nonpos hy]
      by_cases hyb : -b < y
      · rw [indicator_of_mem (show y ∈ Ioc (-b) 0 from ⟨hyb, hy⟩)]
        have h3 : -y < A / (1 - β) := by rw [← hb]; linarith
        rw [lt_div_iff₀ h2] at h3
        rw [max_eq_right (by linarith)]
        ring
      · rw [indicator_of_notMem (fun h : y ∈ Ioc (-b) 0 => hyb h.1)]
        have h3 : A / (1 - β) ≤ -y := by rw [← hb]; linarith
        rw [div_le_iff₀ h2] at h3
        rw [max_eq_left (by linarith)]
  have c1 : Continuous fun y : ℝ => A - (1 + β) * y := by fun_prop
  have c2 : Continuous fun y : ℝ => A + (1 - β) * y := by fun_prop
  have i1 : IntegrableOn (fun y : ℝ => A - (1 + β) * y) (Ioc 0 a) :=
    c1.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have i2 : IntegrableOn (fun y : ℝ => A + (1 - β) * y) (Ioc (-b) 0) :=
    c2.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have I1 : ∫ y, (Ioc 0 a).indicator (fun y => A - (1 + β) * y) y = A ^ 2 / (2 * (1 + β)) := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ha0,
      intervalIntegral.integral_sub (g := fun y => (1 + β) * y)
        (continuous_const.intervalIntegrable _ _)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, ha]
    simp only [smul_eq_mul]
    field_simp
    ring
  have I2 : ∫ y, (Ioc (-b) 0).indicator (fun y => A + (1 - β) * y) y = A ^ 2 / (2 * (1 - β)) := by
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_add (g := fun y => (1 - β) * y)
        (continuous_const.intervalIntegrable _ _)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, hb]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [key]
  refine ⟨(i1.integrable_indicator measurableSet_Ioc).add
    (i2.integrable_indicator measurableSet_Ioc), ?_⟩
  rw [integral_add (i1.integrable_indicator measurableSet_Ioc)
    (i2.integrable_indicator measurableSet_Ioc), I1, I2]
  have h3 : (1 : ℝ) - β ^ 2 = (1 + β) * (1 - β) := by ring
  rw [h3]
  field_simp
  ring

lemma integral_indicator_sq {R : ℝ} (hR : 0 ≤ R) (c : ℝ) :
    Integrable ((Icc (-R) R).indicator fun y : ℝ => c * y ^ 2) ∧
      ∫ y, (Icc (-R) R).indicator (fun y : ℝ => c * y ^ 2) y = c * (2 * R ^ 3 / 3) := by
  have c1 : Continuous fun y : ℝ => c * y ^ 2 := by fun_prop
  refine ⟨c1.integrableOn_Icc.integrable_indicator measurableSet_Icc, ?_⟩
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
    integral_pow]
  push_cast
  ring

lemma integral_tent_one :
    Integrable (fun y : ℝ => max 0 (1 - |y|)) ∧ ∫ y : ℝ, max 0 (1 - |y|) = 1 := by
  have := integral_tent (A := 1) (β := 0) zero_le_one (by simp)
  simpa using this

/-! ### The removed mass -/

/-- The mass `g_t(s) = ∫ (d(s - t y) - |y|)₊ dy` removed by the cut from the section along the
line `z + t y = s`. -/
noncomputable def cutMass (q t s : ℝ) : ℝ := ∫ y, max 0 (cut q (s - t * y) - |y|)

lemma integrable_cut_shift (q t s : ℝ) :
    Integrable fun y : ℝ => max 0 (cut q (s - t * y) - |y|) := by
  refine Integrable.mono' integral_tent_one.1 ?_ (ae_of_all _ fun y => ?_)
  · have h1 : Measurable fun y : ℝ => cut q (s - t * y) :=
      (measurable_cut q).comp (measurable_const.sub (measurable_const.mul measurable_id))
    have h2 : Measurable fun y : ℝ => |y| := continuous_abs.measurable
    exact (measurable_const.max (h1.sub h2)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le_max le_rfl (by linarith [cut_le_one q (s - t * y)])

lemma cutMass_nonneg (q t s : ℝ) : 0 ≤ cutMass q t s :=
  integral_nonneg fun _ => le_max_left _ _

/-- The density of `Z + t Y`. -/
lemma lineDensity_planarDensity (q t s : ℝ) :
    lineDensity (planarDensity q) t s = kq q * (1 - cutMass q t s) := by
  unfold lineDensity cutMass
  simp_rw [planarDensity_eq]
  rw [integral_const_mul, integral_sub integral_tent_one.1 (integrable_cut_shift q t s),
    integral_tent_one.2]

lemma cutMass_zero (q s : ℝ) : cutMass q 0 s = cut q s ^ 2 := by
  unfold cutMass
  have := (integral_tent (A := cut q s) (β := 0) (cut_nonneg q s) (by simp)).2
  simpa using this

/-- The density of `Z`: `p = k_q (1 - d²)`. -/
lemma lineDensity_planarDensity_zero (q s : ℝ) :
    lineDensity (planarDensity q) 0 s = kq q * (1 - cut q s ^ 2) := by
  rw [lineDensity_planarDensity, cutMass_zero]

lemma lineDensity_planarDensity_le (q t s : ℝ) : lineDensity (planarDensity q) t s ≤ kq q := by
  rw [lineDensity_planarDensity]
  nlinarith [kq_nonneg q, cutMass_nonneg q t s]

/-! ### The Taylor expansion of `δ` -/

/-- `δ'(s) = 1 / (√q (1 - s)²)` for `0 ≤ s < 1`. -/
noncomputable def dslope (q s : ℝ) : ℝ := 1 / (√q * (1 - s) ^ 2)

/-- `Q(s) = 2 / (√q (1 - s)³)`, which bounds the second-order Taylor coefficient of `δ` on
`[0, (1 + s)/2]`. -/
noncomputable def dcurv (q s : ℝ) : ℝ := 2 / (√q * (1 - s) ^ 3)

lemma dslope_nonneg (q : ℝ) {s : ℝ} (hs : s < 1) : 0 ≤ dslope q s := by
  unfold dslope
  have : 0 < 1 - s := by linarith
  positivity

lemma dcurv_nonneg (q : ℝ) {s : ℝ} (hs : s < 1) : 0 ≤ dcurv q s := by
  unfold dcurv
  have : 0 < 1 - s := by linarith
  positivity

lemma delta_taylor {q : ℝ} (hq : 0 < q) {s x : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hx0 : 0 ≤ x)
    (hx1 : x < 1) :
    delta q x = delta q s + dslope q s * (x - s) +
      (x - s) ^ 2 / (√q * (1 - x) * (1 - s) ^ 2) := by
  unfold delta dslope
  rw [abs_of_nonneg hs0, abs_of_nonneg hx0]
  have := Real.sqrt_pos.2 hq
  have h1 : 1 - s ≠ 0 := by linarith
  have h2 : 1 - x ≠ 0 := by linarith
  field_simp
  ring

/-- The removed triangle on the line `z + t y = s` lies below a sheared triangle plus a quadratic
error. -/
lemma cut_shift_le {q : ℝ} (hq : 1 ≤ q) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ht0 : 0 ≤ t)
    (ht : t ≤ (1 - s) / 2) (h1 : t * dslope q s ≤ 1 / 4) (h2 : t ^ 2 * dcurv q s ≤ 1 / 4)
    (y : ℝ) :
    max 0 (cut q (s - t * y) - |y|) ≤ max 0 (delta q s - |y| - t * dslope q s * y) +
      (Icc (-(2 * delta q s)) (2 * delta q s)).indicator
        (fun y => t ^ 2 * dcurv q s * y ^ 2) y := by
  have hq0 : 0 < q := by linarith
  have hsq : 1 ≤ √q := Real.one_le_sqrt.2 hq
  have hds := dslope_nonneg q hs1
  have hdc := dcurv_nonneg q hs1
  have hRHS : 0 ≤ max 0 (delta q s - |y| - t * dslope q s * y) +
      (Icc (-(2 * delta q s)) (2 * delta q s)).indicator
        (fun y => t ^ 2 * dcurv q s * y ^ 2) y :=
    add_nonneg (le_max_left _ _) (indicator_nonneg (fun y _ => by positivity) _)
  set x := s - t * y with hx
  rcases le_or_gt (cut q x - |y|) 0 with hle | hgt
  · rw [max_eq_left hle]
    exact hRHS
  have hy1 : |y| < 1 := by linarith [cut_le_one q x]
  have hty : |t * y| ≤ t := by
    rw [abs_mul, abs_of_nonneg ht0]
    nlinarith [abs_nonneg y]
  obtain ⟨hty1, hty2⟩ := abs_le.1 hty
  have hxlt : x < 1 := by rw [hx]; linarith
  have hxgt : -1 < x := by rw [hx]; linarith
  have hxabs : |x| < 1 := abs_lt.2 ⟨hxgt, hxlt⟩
  have hcut : cut q x ≤ delta q x := cut_le_delta q hxabs
  have hx0 : 0 ≤ x := by
    by_contra hneg
    rw [not_le] at hneg
    have : delta q x ≤ |y| := by
      rw [delta_le_iff hq0 hxabs, abs_of_neg hneg]
      have h3 : -x ≤ t * |y| := by
        have : t * y ≤ t * |y| := mul_le_mul_of_nonneg_left (le_abs_self y) ht0
        rw [hx]
        linarith
      have h4 : (1 : ℝ) / 2 ≤ 1 - -x := by rw [hx]; linarith
      have h5 : (1 : ℝ) / 2 ≤ √q * (1 - -x) := by nlinarith
      have h6 : t ≤ 1 / 2 := by linarith
      nlinarith [abs_nonneg y]
    linarith
  have hT := delta_taylor hq0 hs0 hs1 hx0 hxlt
  have hxs : x - s = -(t * y) := by rw [hx]; ring
  have hrem : (x - s) ^ 2 / (√q * (1 - x) * (1 - s) ^ 2) ≤ t ^ 2 * dcurv q s * y ^ 2 := by
    unfold dcurv
    rw [hxs]
    have h1x : (1 - s) / 2 ≤ 1 - x := by rw [hx]; linarith
    have hs' : 0 < 1 - s := by linarith
    have hx' : 0 < 1 - x := by linarith
    rw [div_le_iff₀ (by positivity)]
    have e : t ^ 2 * (2 / (√q * (1 - s) ^ 3)) * y ^ 2 * (√q * (1 - x) * (1 - s) ^ 2) =
        (t * y) ^ 2 * (2 * (1 - x) / (1 - s)) := by
      field_simp
    rw [e, neg_sq]
    have : 1 ≤ 2 * (1 - x) / (1 - s) := by
      rw [le_div_iff₀ hs']
      linarith
    nlinarith [sq_nonneg (t * y)]
  have hmain : cut q x - |y| ≤
      (delta q s - |y| - t * dslope q s * y) + t ^ 2 * dcurv q s * y ^ 2 := by
    have : dslope q s * (x - s) = -(t * dslope q s * y) := by rw [hxs]; ring
    linarith
  have hind : y ∈ Icc (-(2 * delta q s)) (2 * delta q s) := by
    rw [mem_Icc, ← abs_le]
    have h3 : -(t * dslope q s * y) ≤ |y| / 4 := by
      have h3' : -(t * dslope q s * y) ≤ t * dslope q s * |y| := by
        have := mul_le_mul_of_nonneg_left (neg_le_abs y) (mul_nonneg ht0 hds)
        linarith
      nlinarith [abs_nonneg y, mul_nonneg ht0 hds]
    have h4 : t ^ 2 * dcurv q s * y ^ 2 ≤ |y| / 4 := by
      have h4' : y ^ 2 ≤ |y| := by
        rw [← sq_abs]
        nlinarith [abs_nonneg y]
      nlinarith [mul_nonneg (sq_nonneg t) hdc, abs_nonneg y]
    linarith
  rw [max_eq_right hgt.le, indicator_of_mem hind]
  linarith [le_max_right 0 (delta q s - |y| - t * dslope q s * y)]

/-- The removed mass on the line `z + t y = s`: the first-order terms cancel. -/
lemma cutMass_le {q : ℝ} (hq : 1 ≤ q) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (ht0 : 0 ≤ t)
    (ht : t ≤ (1 - s) / 2) (h1 : t * dslope q s ≤ 1 / 4) (h2 : t ^ 2 * dcurv q s ≤ 1 / 4) :
    cutMass q t s ≤ delta q s ^ 2 / (1 - (t * dslope q s) ^ 2) +
      t ^ 2 * dcurv q s * (16 / 3 * delta q s ^ 3) := by
  have hδ : 0 ≤ delta q s := delta_nonneg q (by rw [abs_of_nonneg hs0]; exact hs1.le)
  have hds := dslope_nonneg q hs1
  have hβ : |t * dslope q s| < 1 := by
    rw [abs_of_nonneg (mul_nonneg ht0 hds)]
    linarith
  have hA := integral_tent hδ hβ
  have hB := integral_indicator_sq (R := 2 * delta q s) (by positivity) (t ^ 2 * dcurv q s)
  calc cutMass q t s
      ≤ ∫ y, (max 0 (delta q s - |y| - t * dslope q s * y) +
          (Icc (-(2 * delta q s)) (2 * delta q s)).indicator
            (fun y => t ^ 2 * dcurv q s * y ^ 2) y) :=
        integral_mono (integrable_cut_shift q t s) (hA.1.add hB.1)
          (fun y => cut_shift_le hq hs0 hs1 ht0 ht h1 h2 y)
    _ = delta q s ^ 2 / (1 - (t * dslope q s) ^ 2) +
          t ^ 2 * dcurv q s * (16 / 3 * delta q s ^ 3) := by
        rw [integral_add hA.1 hB.1, hA.2, hB.2]
        ring

/-- A lower bound for the density of `Z + t Y` at `0 ≤ s < 1`:
`p_t(s) ≥ k_q (1 - δ²) - k_q t² (2 δ² δ'² + (16/3) Q δ³)`. -/
lemma lineDensity_planarDensity_ge {q : ℝ} (hq : 1 ≤ q) {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (ht0 : 0 ≤ t) (ht : t ≤ (1 - s) / 2) (h1 : t * dslope q s ≤ 1 / 4)
    (h2 : t ^ 2 * dcurv q s ≤ 1 / 4) :
    kq q * (1 - delta q s ^ 2) - kq q * t ^ 2 *
        (2 * delta q s ^ 2 * dslope q s ^ 2 + 16 / 3 * dcurv q s * delta q s ^ 3) ≤
      lineDensity (planarDensity q) t s := by
  rw [lineDensity_planarDensity]
  have h := cutMass_le hq hs0 hs1 ht0 ht h1 h2
  have hds := dslope_nonneg q hs1
  have hβ0 : 0 ≤ t * dslope q s := mul_nonneg ht0 hds
  have hβ : (t * dslope q s) ^ 2 ≤ 1 / 16 := by nlinarith
  have h3 : delta q s ^ 2 / (1 - (t * dslope q s) ^ 2) ≤
      delta q s ^ 2 + 2 * delta q s ^ 2 * (t * dslope q s) ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (delta q s), sq_nonneg (t * dslope q s),
      mul_nonneg (sq_nonneg (delta q s)) (sq_nonneg (t * dslope q s)),
      mul_nonneg (mul_nonneg (sq_nonneg (delta q s)) (sq_nonneg (t * dslope q s)))
        (sub_nonneg.2 hβ)]
  have h4 : cutMass q t s ≤ delta q s ^ 2 + 2 * delta q s ^ 2 * (t * dslope q s) ^ 2 +
      t ^ 2 * dcurv q s * (16 / 3 * delta q s ^ 3) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (kq_nonneg q)
  have e : kq q * (delta q s ^ 2 + 2 * delta q s ^ 2 * (t * dslope q s) ^ 2 +
      t ^ 2 * dcurv q s * (16 / 3 * delta q s ^ 3)) = kq q * delta q s ^ 2 + kq q * t ^ 2 *
        (2 * delta q s ^ 2 * dslope q s ^ 2 + 16 / 3 * dcurv q s * delta q s ^ 3) := by ring
  linarith

end ThreeDim

end BNT
