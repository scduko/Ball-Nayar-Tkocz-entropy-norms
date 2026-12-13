/-
# A one-variable inequality for the exponential example (Section 9.2)

For `q > 2` put `r(s) = s / ((q-1)s + 1)` and `ψ(s) = r(s)^q`, so that
`Γ(q) ψ(s) = ∫₀^∞ z^{q-1} e^{-(q-1)z} e^{-z/s} dz`. We prove that
`ψ(1+t) - ψ(1-t) > 2t q^{-q} = 2t ψ'(1)` for all small `t > 0`.

Indeed `ψ' = q g` with `g(s) = r(s)^{q-1} / ((q-1)s+1)^2`, `g' = -(q-1) k` with
`k(s) = (2s-1) r(s)^{q-2} / ((q-1)s+1)^4`, and
`k'(s) = r(s)^{q-3} (6(q-1)s(1-s) - (q-2)) / ((q-1)s+1)^6` is negative near `s = 1` exactly because
`q > 2`. Hence `g` is strictly convex near `1`, and the claim follows by integrating twice.
-/
import BNT.Defs

open Real Set

namespace BNT

namespace Exponential

/-- A function vanishing at `0` whose derivative is positive on `(0, δ)` is positive on
`(0, δ]`. -/
lemma pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} {δ : ℝ} (h0 : f 0 = 0)
    (hf : ∀ t ∈ Icc 0 δ, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Ioo 0 δ, 0 < f' t)
    {t : ℝ} (ht : t ∈ Ioc 0 δ) : 0 < f t := by
  have hmono : StrictMonoOn f (Icc 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 δ)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hf x (Ioo_subset_Icc_self hx)).deriv]
    exact hpos x hx
  have := hmono (left_mem_Icc.2 (ht.1.le.trans ht.2)) ⟨ht.1.le, ht.2⟩ ht.1
  rwa [h0] at this

/-- The ratio `r(s) = s / ((q-1)s + 1)`. -/
noncomputable def rat (q s : ℝ) : ℝ := s / ((q - 1) * s + 1)

/-- `g(s) = r(s)^{q-1} / ((q-1)s+1)^2`, so that `(r^q)' = q g`. -/
noncomputable def gfun (q s : ℝ) : ℝ := rat q s ^ (q - 1) / ((q - 1) * s + 1) ^ 2

/-- `k(s) = (2s-1) r(s)^{q-2} / ((q-1)s+1)^4`, so that `g' = -(q-1) k`. -/
noncomputable def kfun (q s : ℝ) : ℝ := (2 * s - 1) * rat q s ^ (q - 2) / ((q - 1) * s + 1) ^ 4

section

variable {q s : ℝ}

lemma den_pos (hq : 1 < q) (hs : 0 < s) : 0 < (q - 1) * s + 1 := by
  have := mul_pos (sub_pos.2 hq) hs
  linarith

lemma rat_pos (hq : 1 < q) (hs : 0 < s) : 0 < rat q s := div_pos hs (den_pos hq hs)

lemma rat_one : rat q 1 = 1 / q := by
  simp [rat]

lemma hasDerivAt_den : HasDerivAt (fun s : ℝ => (q - 1) * s + 1) (q - 1) s := by
  simpa using ((hasDerivAt_id s).const_mul (q - 1)).add_const 1

lemma hasDerivAt_rat (hq : 1 < q) (hs : 0 < s) :
    HasDerivAt (rat q) (1 / ((q - 1) * s + 1) ^ 2) s := by
  have hd := (den_pos hq hs).ne'
  have h := (hasDerivAt_id s).fun_div hasDerivAt_den hd
  simp only [id] at h
  refine (show HasDerivAt (rat q) _ s from h).congr_deriv ?_
  field_simp
  ring

lemma hasDerivAt_rat_rpow (hq : 1 < q) (hs : 0 < s) :
    HasDerivAt (fun s => rat q s ^ q) (q * gfun q s) s := by
  have hd := (den_pos hq hs).ne'
  refine ((hasDerivAt_rat hq hs).rpow_const (p := q) (Or.inl (rat_pos hq hs).ne')).congr_deriv ?_
  rw [gfun]
  ring

lemma hasDerivAt_gfun (hq : 1 < q) (hs : 0 < s) :
    HasDerivAt (gfun q) (-(q - 1) * kfun q s) s := by
  have hd := (den_pos hq hs).ne'
  have hr := (rat_pos hq hs).ne'
  have h := ((hasDerivAt_rat hq hs).rpow_const (p := q - 1) (Or.inl hr)).fun_div
    ((hasDerivAt_den (q := q) (s := s)).fun_pow 2) (pow_ne_zero 2 hd)
  refine (show HasDerivAt (gfun q) _ s from h).congr_deriv ?_
  have e1 : rat q s ^ (q - 1) = rat q s ^ (q - 2) * rat q s := by
    rw [← Real.rpow_add_one hr]
    congr 1
    ring
  have e2 : rat q s = s / ((q - 1) * s + 1) := rfl
  rw [show q - 1 - 1 = q - 2 by ring, e1, kfun]
  set R := rat q s ^ (q - 2)
  rw [e2]
  field_simp
  ring

lemma hasDerivAt_kfun (hq : 1 < q) (hs : 0 < s) :
    HasDerivAt (kfun q)
      (rat q s ^ (q - 3) * (6 * (q - 1) * (s * (1 - s)) - (q - 2)) / ((q - 1) * s + 1) ^ 6) s := by
  have hd := (den_pos hq hs).ne'
  have hr := (rat_pos hq hs).ne'
  have h2 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
  have h := (h2.fun_mul ((hasDerivAt_rat hq hs).rpow_const (p := q - 2) (Or.inl hr))).fun_div
    ((hasDerivAt_den (q := q) (s := s)).fun_pow 4) (pow_ne_zero 4 hd)
  refine (show HasDerivAt (kfun q) _ s from h).congr_deriv ?_
  have e1 : rat q s ^ (q - 2) = rat q s ^ (q - 3) * rat q s := by
    rw [← Real.rpow_add_one hr]
    congr 1
    ring
  have e2 : rat q s = s / ((q - 1) * s + 1) := rfl
  rw [show q - 2 - 1 = q - 3 by ring, e1]
  set R := rat q s ^ (q - 3)
  rw [e2]
  field_simp
  ring

/-- The radius `δ(q) = (q-2) / (12(q-1))` of the interval around `s = 1` on which `k` is strictly
decreasing. -/
noncomputable def rad (q : ℝ) : ℝ := (q - 2) / (12 * (q - 1))

lemma rad_pos (hq : 2 < q) : 0 < rad q := div_pos (by linarith) (by linarith)

lemma rad_lt (hq : 2 < q) : rad q < 1 / 12 := by
  rw [rad, div_lt_iff₀ (by linarith)]
  linarith

/-- `k` is strictly decreasing near `s = 1` when `q > 2`. -/
lemma strictAntiOn_kfun (hq : 2 < q) : StrictAntiOn (kfun q) (Icc (1 - rad q) (1 + rad q)) := by
  have hq1 : 1 < q := by linarith
  have hδ1 := rad_lt hq
  have h6 : 6 * (q - 1) * rad q = (q - 2) / 2 := by
    rw [rad]
    field_simp
    ring
  have hpos : ∀ s ∈ Icc (1 - rad q) (1 + rad q), 0 < s := fun s hs => by linarith [hs.1]
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun s hs => (hasDerivAt_kfun hq1 (hpos s hs)).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [interior_Icc] at hs
  have hs0 : 0 < s := by linarith [hs.1]
  rw [(hasDerivAt_kfun hq1 hs0).deriv]
  have hN : 6 * (q - 1) * (s * (1 - s)) - (q - 2) < 0 := by
    have h1 : s * (1 - s) ≤ rad q := by
      rcases le_or_gt 1 s with h | h
      · nlinarith [mul_nonneg hs0.le (sub_nonneg.2 h), rad_pos hq]
      · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h), hs.1]
    have : 6 * (q - 1) * (s * (1 - s)) ≤ 6 * (q - 1) * rad q :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (rat_pos hq1 hs0) _) hN)
    (pow_pos (den_pos hq1 hs0) 6)

/-- The second difference of `g` at `s = 1` is positive: `g` is strictly convex near `1`. -/
lemma gfun_second_diff_pos (hq : 2 < q) {t : ℝ} (ht : t ∈ Ioc 0 (rad q)) :
    0 < gfun q (1 + t) + gfun q (1 - t) - 2 * gfun q 1 := by
  have hq1 : 1 < q := by linarith
  have hδ1 := rad_lt hq
  refine pos_of_hasDerivAt_pos (f := fun t => gfun q (1 + t) + gfun q (1 - t) - 2 * gfun q 1)
    (f' := fun t => -(q - 1) * kfun q (1 + t) + -(-(q - 1) * kfun q (1 - t))) (δ := rad q)
    ?_ ?_ ?_ ht
  · simp only [add_zero, sub_zero]
    ring
  · intro u hu
    have h1 := HasDerivAt.comp_const_add 1 u
      (hasDerivAt_gfun hq1 (s := 1 + u) (by linarith [hu.1]))
    have h2 := HasDerivAt.comp_const_sub 1 u
      (hasDerivAt_gfun hq1 (s := 1 - u) (by linarith [hu.2]))
    exact (h1.fun_add h2).sub_const _
  · intro u hu
    have h := strictAntiOn_kfun hq (a := 1 - u) (b := 1 + u)
      ⟨by linarith [hu.2], by linarith [hu.1, hu.2]⟩ ⟨by linarith [hu.1, hu.2], by linarith [hu.2]⟩
      (by linarith [hu.1])
    have := mul_pos (sub_pos.2 hq1) (sub_pos.2 h)
    linarith

/-- For `q > 2` and `0 < t ≤ δ(q)`: `2t q^{-q} < r(1+t)^q - r(1-t)^q`. -/
theorem rat_rpow_gap (hq : 2 < q) {t : ℝ} (ht : t ∈ Ioc 0 (rad q)) :
    2 * t * (1 / q) ^ q < rat q (1 + t) ^ q - rat q (1 - t) ^ q := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hδ1 := rad_lt hq
  have hg1 : q * gfun q 1 = (1 / q) ^ q := by
    have e : (1 / q) ^ q = (1 / q) ^ (q - 1) * (1 / q) := by
      rw [← Real.rpow_add_one (by positivity)]
      congr 1
      ring
    rw [gfun, rat_one, e]
    field_simp
    ring
  have key := pos_of_hasDerivAt_pos
    (f := fun t => rat q (1 + t) ^ q - rat q (1 - t) ^ q - 2 * t * (q * gfun q 1))
    (f' := fun t => q * gfun q (1 + t) - -(q * gfun q (1 - t)) - 2 * (q * gfun q 1))
    (δ := rad q) (by simp) ?_ ?_ ht
  · rw [hg1] at key
    linarith
  · intro u hu
    have h1 := HasDerivAt.comp_const_add 1 u
      (hasDerivAt_rat_rpow hq1 (s := 1 + u) (by linarith [hu.1]))
    have h2 := HasDerivAt.comp_const_sub 1 u
      (hasDerivAt_rat_rpow hq1 (s := 1 - u) (by linarith [hu.2]))
    have h3 : HasDerivAt (fun t : ℝ => 2 * t * (q * gfun q 1)) (2 * (q * gfun q 1)) u := by
      simpa using ((hasDerivAt_id u).const_mul 2).mul_const (q * gfun q 1)
    exact (h1.fun_sub h2).fun_sub h3
  · intro u hu
    have := mul_pos hq0 (gfun_second_diff_pos hq ⟨hu.1, hu.2.le⟩)
    linarith

/-- For `q > 2` there is `t ∈ (0, 1)` with `2t q^{-q} < r(1+t)^q - r(1-t)^q`. -/
theorem exists_rat_rpow_gap (hq : 2 < q) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    2 * t * (1 / q) ^ q < rat q (1 + t) ^ q - rat q (1 - t) ^ q :=
  ⟨rad q, rad_pos hq, by linarith [rad_lt hq], rat_rpow_gap hq ⟨rad_pos hq, le_rfl⟩⟩

end

end Exponential

end BNT
