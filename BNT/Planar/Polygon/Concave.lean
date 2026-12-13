/-
# Concave functions as integrals of antitone slopes

Two elementary facts on an interval:

* a primitive of an antitone function is concave;
* a concave Lipschitz function on `[-R, R]` is the primitive of an antitone function (its right
  derivative, extended by the Lipschitz bounds at the endpoints).
-/
import BNT.Defs

open Set Filter Topology MeasureTheory

namespace BNT

namespace Polygon

/-- A primitive of an antitone function is concave. -/
lemma concaveOn_of_integral_antitoneOn {u v c : ℝ} {a G : ℝ → ℝ} (hc : c ∈ Icc u v)
    (ha : AntitoneOn a (Icc u v)) (hG : ∀ z ∈ Icc u v, G z = G c + ∫ s in c..z, a s) :
    ConcaveOn ℝ (Icc u v) G := by
  have hint : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, IntervalIntegrable a volume x y := fun x hx y hy =>
    (ha.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hsub : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, G y - G x = ∫ s in x..y, a s := fun x hx y hy => by
    rw [hG y hy, hG x hx,
      ← intervalIntegral.integral_interval_sub_left (hint c hc y hy) (hint c hc x hx)]
    ring
  refine concaveOn_of_slope_anti_adjacent (convex_Icc u v) ?_
  intro x y z hx hz hxy hyz
  have hy : y ∈ Icc u v := ⟨hx.1.trans hxy.le, hyz.le.trans hz.2⟩
  rw [hsub y hy z hz, hsub x hx y hy]
  have h1 : ∫ s in y..z, a s ≤ a y * (z - y) := by
    have := intervalIntegral.integral_mono_on hyz.le (hint y hy z hz)
      (intervalIntegrable_const (c := a y))
      (fun s hs => ha hy ⟨hy.1.trans hs.1, hs.2.trans hz.2⟩ hs.1)
    simpa [mul_comm] using this
  have h2 : a y * (y - x) ≤ ∫ s in x..y, a s := by
    have := intervalIntegral.integral_mono_on hxy.le (intervalIntegrable_const (c := a y))
      (hint x hx y hy) (fun s hs => ha ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩ hy hs.2)
    simpa [mul_comm] using this
  calc (∫ s in y..z, a s) / (z - y) ≤ a y := by rw [div_le_iff₀ (sub_pos.2 hyz)]; exact h1
    _ ≤ (∫ s in x..y, a s) / (y - x) := by rw [le_div_iff₀ (sub_pos.2 hxy)]; exact h2

/-- A concave Lipschitz function on `[-R, R]` is the primitive of an antitone function. -/
theorem exists_antitoneOn_integral_of_concaveOn {R L : ℝ} (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Icc (-R) R) g)
    (hL : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, |g y - g x| ≤ L * |y - x|) :
    ∃ a : ℝ → ℝ, AntitoneOn a (Icc (-R) R) ∧
      ∀ z ∈ Icc (-R) R, g z = g 0 + ∫ s in (0 : ℝ)..z, a s := by
  have hL0 : 0 ≤ L := by
    have h := hL (-R) ⟨le_rfl, by linarith⟩ R ⟨by linarith, le_rfl⟩
    have h2 : 0 < |R - -R| := abs_pos.2 (by linarith)
    by_contra hneg
    have : L * |R - -R| < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) h2
    linarith [abs_nonneg (g R - g (-R))]
  have hcont : ContinuousOn g (Icc (-R) R) := by
    have hlip : LipschitzOnWith L.toNNReal g (Icc (-R) R) :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL0]
        exact hL y hy x hx
    exact hlip.continuousOn
  have hconv : ConvexOn ℝ (Icc (-R) R) (-g) := hg.neg
  -- the right derivative of `g` in the interior
  set r : ℝ → ℝ := fun x => -derivWithin (-g) (Ioi x) x with hr
  have hderiv : ∀ x ∈ Ioo (-R) R, HasDerivWithinAt g (r x) (Ioi x) x := by
    intro x hx
    have h := (hconv.hasDerivWithinAt_rightDeriv_of_mem_interior
      (by rw [interior_Icc]; exact hx)).neg
    simpa using h
  have hr_anti : AntitoneOn r (Ioo (-R) R) := by
    have h := hconv.monotoneOn_rightDeriv
    rw [interior_Icc] at h
    intro x hx y hy hxy
    exact neg_le_neg (h hx hy hxy)
  have hr_bound : ∀ x ∈ Ioo (-R) R, |r x| ≤ L := by
    intro x hx
    have h := hderiv x hx
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h
    have h' := h.abs
    refine le_of_tendsto h' ?_
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    rw [slope_def_field, abs_div]
    have hpos : 0 < |y - x| := abs_pos.2 (sub_pos.2 hy.1).ne'
    rw [div_le_iff₀ hpos]
    exact hL x ⟨hx.1.le, hx.2.le⟩ y ⟨hx.1.le.trans hy.1.le, hy.2.le⟩
  -- extend by the Lipschitz bounds at the endpoints
  set a : ℝ → ℝ := fun x => if x ≤ -R then L else if R ≤ x then -L else r x with ha
  have ha_int : ∀ x ∈ Ioo (-R) R, a x = r x := fun x hx => by
    simp only [ha, ite_eq_right (not_le.2 hx.1), ite_eq_right (not_le.2 hx.2)]
  have ha_le : ∀ x, a x ≤ L := by
    intro x
    simp only [ha]
    split_ifs with h1 h2
    · exact le_rfl
    · linarith
    · exact (abs_le.1 (hr_bound x ⟨not_le.1 h1, not_le.1 h2⟩)).2
  have ha_ge : ∀ x, -L ≤ a x := by
    intro x
    simp only [ha]
    split_ifs with h1 h2
    · linarith
    · exact le_rfl
    · exact (abs_le.1 (hr_bound x ⟨not_le.1 h1, not_le.1 h2⟩)).1
  have ha_anti : AntitoneOn a (Icc (-R) R) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hx.1 with hx1 | hx1
    · have : a x = L := by simp only [ha, ite_eq_left hx1.ge]
      rw [this]; exact ha_le y
    rcases eq_or_lt_of_le hy.2 with hy2 | hy2
    · have : a y = -L := by
        simp only [ha, ite_eq_right (not_le.2 (hx1.trans_le hxy)), ite_eq_left hy2.ge]
      rw [this]; exact ha_ge x
    have hx' : x ∈ Ioo (-R) R := ⟨hx1, hxy.trans_lt hy2⟩
    have hy' : y ∈ Ioo (-R) R := ⟨hx1.trans_le hxy, hy2⟩
    rw [ha_int x hx', ha_int y hy']
    exact hr_anti hx' hy' hxy
  have hint : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, IntervalIntegrable a volume x y :=
    fun x hx y hy => (ha_anti.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hftc : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, x ≤ y → ∫ s in x..y, a s = g y - g x := by
    intro x hx y hy hxy
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy
      (hcont.mono (Icc_subset_Icc hx.1 hy.2)) (fun s hs => ?_) (hint x hx y hy)
    have hs' : s ∈ Ioo (-R) R := ⟨hx.1.trans_lt hs.1, hs.2.trans_le hy.2⟩
    rw [ha_int s hs']
    exact hderiv s hs'
  have h0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  refine ⟨a, ha_anti, fun z hz => ?_⟩
  rcases le_total 0 z with h | h
  · rw [hftc 0 h0 z hz h]; ring
  · rw [intervalIntegral.integral_symm, hftc z hz 0 h0 h]; ring

end Polygon

end BNT
