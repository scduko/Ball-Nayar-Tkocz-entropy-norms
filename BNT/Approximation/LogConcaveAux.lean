/-
# Auxiliary facts on log-concave functions

Stability of log-concavity under truncation by a constant, restriction to a convex set and
division by a positive constant; monotonicity and almost-everywhere continuity of even
log-concave functions on `ℝ`; line densities of general even log-concave planar functions.
-/
import BNT.Prekopa

open MeasureTheory Real Set Filter Topology

namespace BNT.Approx

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma isLogConcave_min_const {f : E → ℝ} (hf : IsLogConcave f) {M : ℝ} (hM : 0 ≤ M) :
    IsLogConcave (fun x => min (f x) M) := by
  refine ⟨fun x => le_min (hf.nonneg x) hM, fun x y θ h0 h1 => ?_⟩
  have hx := le_min (hf.nonneg x) hM
  have hy := le_min (hf.nonneg y) hM
  refine le_min ?_ ?_
  · calc min (f x) M ^ (1 - θ) * min (f y) M ^ θ ≤ f x ^ (1 - θ) * f y ^ θ :=
          mul_le_mul (Real.rpow_le_rpow hx (min_le_left _ _) (by linarith))
            (Real.rpow_le_rpow hy (min_le_left _ _) h0) (Real.rpow_nonneg hy _)
            (Real.rpow_nonneg (hf.nonneg x) _)
      _ ≤ f ((1 - θ) • x + θ • y) := hf.2 x y θ h0 h1
  · calc min (f x) M ^ (1 - θ) * min (f y) M ^ θ ≤ M ^ (1 - θ) * M ^ θ :=
          mul_le_mul (Real.rpow_le_rpow hx (min_le_right _ _) (by linarith))
            (Real.rpow_le_rpow hy (min_le_right _ _) h0) (Real.rpow_nonneg hy _)
            (Real.rpow_nonneg hM _)
      _ = M := by rw [← Real.rpow_add' hM (by ring_nf; norm_num)]; ring_nf; exact Real.rpow_one M

lemma isLogConcave_indicator {f : E → ℝ} (hf : IsLogConcave f) {s : Set E} (hs : Convex ℝ s) :
    IsLogConcave (s.indicator f) := by
  have hnn : ∀ x, 0 ≤ s.indicator f x := fun x => Set.indicator_nonneg (fun y _ => hf.nonneg y) x
  refine ⟨hnn, fun x y θ h0 h1 => ?_⟩
  rcases h0.eq_or_lt with rfl | h0'
  · simp
  rcases h1.eq_or_lt with rfl | h1'
  · simp
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · have hxy : (1 - θ) • x + θ • y ∈ s := hs hx hy (by linarith) h0 (by ring)
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
      exact hf.2 x y θ h0 h1
    · rw [Set.indicator_of_notMem hy, Real.zero_rpow h0'.ne', mul_zero]
      exact hnn _
  · rw [Set.indicator_of_notMem hx, Real.zero_rpow (by linarith), zero_mul]
    exact hnn _

lemma isLogConcave_div_const {f : E → ℝ} (hf : IsLogConcave f) {c : ℝ} (hc : 0 < c) :
    IsLogConcave (fun x => f x / c) := by
  refine ⟨fun x => div_nonneg (hf.nonneg x) hc.le, fun x y θ h0 h1 => ?_⟩
  rw [Real.div_rpow (hf.nonneg x) hc.le, Real.div_rpow (hf.nonneg y) hc.le, div_mul_div_comm,
    ← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
  exact div_le_div_of_nonneg_right (hf.2 x y θ h0 h1) hc.le

end General

section OneDim

variable {p : ℝ → ℝ}

/-- An even log-concave function on `ℝ` is nonincreasing on `[0, ∞)`. -/
lemma antitoneOn_of_isLogConcave_even (hp : IsLogConcave p) (heven : ∀ z, p (-z) = p z) :
    AntitoneOn p (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  rcases hb.eq_or_lt with hb0 | hb0
  · have : a = b := le_antisymm (hb0 ▸ hab) (hb0 ▸ ha)
    rw [this]
  set θ := a / b with hθ
  have hθ0 : 0 ≤ θ := div_nonneg ha hb0.le
  have hθ1 : θ ≤ 1 := (div_le_one hb0).2 hab
  have h := hp.2 0 b θ hθ0 hθ1
  have e : (1 - θ) • (0 : ℝ) + θ • b = a := by
    rw [smul_eq_mul, smul_eq_mul, mul_zero, zero_add, hθ, div_mul_cancel₀ _ hb0.ne']
  rw [e] at h
  have hmax : p b ≤ p 0 := by
    have h' := hp.2 b (-b) (1 / 2) (by norm_num) (by norm_num)
    have e' : (1 - 1 / 2 : ℝ) • b + (1 / 2 : ℝ) • (-b) = 0 := by
      simp only [smul_eq_mul]; ring
    rw [e', heven] at h'
    calc p b = p b ^ (1 - 1 / 2 : ℝ) * p b ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add' (hp.nonneg b) (by norm_num)]; norm_num
      _ ≤ p 0 := h'
  calc p b = p b ^ (1 - θ) * p b ^ θ := by
        rw [← Real.rpow_add' (hp.nonneg b) (by ring_nf; norm_num)]
        ring_nf
        exact (Real.rpow_one _).symm
    _ ≤ p 0 ^ (1 - θ) * p b ^ θ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hp.nonneg b) hmax (by linarith))
          (Real.rpow_nonneg (hp.nonneg b) _)
    _ ≤ p a := h

/-- An even log-concave function on `ℝ` is continuous outside a countable set. -/
lemma countable_not_continuousAt_of_isLogConcave_even (hp : IsLogConcave p)
    (heven : ∀ z, p (-z) = p z) : {z | ¬ContinuousAt p z}.Countable := by
  set m : ℝ → ℝ := fun u => p (max u 0) with hm
  have hmono : Antitone m := by
    intro u v huv
    exact antitoneOn_of_isLogConcave_even hp heven (le_max_right u 0 : (0 : ℝ) ≤ max u 0)
      (le_max_right v 0 : (0 : ℝ) ≤ max v 0) (max_le_max huv le_rfl)
  have hD := hmono.countable_not_continuousAt
  refine (((countable_singleton (0 : ℝ)).union hD).union (hD.image (fun u => -u))).mono ?_
  intro z hz
  simp only [mem_ofPred_eq] at hz
  simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, mem_image]
  rcases lt_trichotomy z 0 with hz0 | hz0 | hz0
  · right
    refine ⟨-z, fun hc => hz ?_, neg_neg z⟩
    have h1 : ContinuousAt (fun u => m (-u)) z := by
      have : ContinuousAt (fun u : ℝ => -u) z := continuous_neg.continuousAt
      exact ContinuousAt.comp (f := fun u : ℝ => -u) (by simpa using hc) this
    refine h1.congr ?_
    filter_upwards [gt_mem_nhds hz0] with u hu
    simp only [hm, max_eq_left (by linarith : (0 : ℝ) ≤ -u)]
    exact heven u
  · left; left; exact hz0
  · left; right
    intro hc
    apply hz
    refine hc.congr ?_
    filter_upwards [lt_mem_nhds hz0] with u hu
    simp only [hm, max_eq_left hu.le]

end OneDim

section Line

/-- Line densities of even planar functions are even. -/
lemma lineDensity_even_of_even {G : ℝ × ℝ → ℝ} (hG : ∀ x, G (-x) = G x) (t z : ℝ) :
    lineDensity G t (-z) = lineDensity G t z := by
  simp only [lineDensity]
  rw [← integral_neg_eq_self]
  congr 1
  funext y
  rw [← hG]
  congr 1
  ext <;> simp; ring

/-- Prékopa: line densities of log-concave planar functions with integrable sections are
log-concave. -/
lemma lineDensity_isLogConcave_of {G : ℝ × ℝ → ℝ} (hG : IsLogConcave G) (t : ℝ)
    (hint : ∀ z, Integrable (fun y => G (z - t * y, y))) : IsLogConcave (lineDensity G t) := by
  have hsh : IsLogConcave (shear t G) := by
    have := hG.comp_linearMap
      ((LinearMap.fst ℝ ℝ ℝ - t • LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ))
    convert this using 1
    funext x
    simp [shear]
  have h := hsh.integral_snd (fun z => by simpa [shear] using hint z)
  simp only [shear] at h
  exact h

end Line

end BNT.Approx
