/-
# Auxiliary lower-integral lemmas for the weighted variance bound

Generic facts about lower Lebesgue integrals of nonnegative functions on the real line:
Tonelli on a triangle, the fundamental theorem of calculus in `lintegral` form, monotone
convergence on `Ioi`, and a Cauchy–Schwarz inequality for derivatives.
-/
import Mathlib

open MeasureTheory Real Set Filter Topology

namespace BNT

/-- Tonelli's theorem on the triangle `{s < r}` inside a set `S`. -/
lemma lintegral_swap_lt {S : Set ℝ} {φ ψ : ℝ → ENNReal}
    (hφ : AEMeasurable φ (volume.restrict S)) (hψ : AEMeasurable ψ (volume.restrict S)) :
    ∫⁻ r in S, ψ r * ∫⁻ s in S ∩ Iio r, φ s = ∫⁻ s in S, φ s * ∫⁻ r in S ∩ Ioi s, ψ r := by
  have h1 : ∀ r, ∫⁻ s in S ∩ Iio r, φ s = ∫⁻ s in S, (Iio r).indicator φ s := by
    intro r
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Set.inter_comm S]
  have h2 : ∀ s, ∫⁻ r in S ∩ Ioi s, ψ r = ∫⁻ r in S, (Ioi s).indicator ψ r := by
    intro s
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_comm S]
  simp_rw [h1, h2]
  calc ∫⁻ r in S, ψ r * ∫⁻ s in S, (Iio r).indicator φ s
      = ∫⁻ r in S, ∫⁻ s in S, ψ r * (Iio r).indicator φ s := by
        refine lintegral_congr fun r => ?_
        rw [lintegral_const_mul'' _ (hφ.indicator measurableSet_Iio)]
    _ = ∫⁻ s in S, ∫⁻ r in S, ψ r * (Iio r).indicator φ s := by
        apply lintegral_lintegral_swap
        have : (Function.uncurry fun r s => ψ r * (Iio r).indicator φ s) =
            fun p : ℝ × ℝ => ψ p.1 * {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => φ p.2) p := by
          ext ⟨r, s⟩
          simp [Set.indicator]
        rw [this]
        exact hψ.comp_fst.mul
          (hφ.comp_snd.indicator (measurableSet_lt measurable_snd measurable_fst))
    _ = ∫⁻ s in S, ∫⁻ r in S, φ s * (Ioi s).indicator ψ r := by
        refine lintegral_congr fun s => lintegral_congr fun r => ?_
        by_cases h : s < r <;> simp [Set.indicator, h, mul_comm]
    _ = _ := by
        refine lintegral_congr fun s => ?_
        rw [lintegral_const_mul'' _ (hψ.indicator measurableSet_Ioi)]

/-- The lower integral of a continuous function, nonnegative on `(x, y)`, is its integral. -/
lemma lintegral_Ioo_ofReal_eq {f : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hf : ContinuousOn f (Icc x y)) (hpos : ∀ t ∈ Ioo x y, 0 ≤ f t) :
    ∫⁻ t in Ioo x y, ENNReal.ofReal (f t) = ENNReal.ofReal (∫ t in x..y, f t) := by
  rw [intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (hf.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioo hpos

/-- The fundamental theorem of calculus in `lintegral` form. -/
lemma lintegral_Ioo_ofReal_deriv {f f' : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hcont : ContinuousOn f (Icc x y)) (hderiv : ∀ t ∈ Ioo x y, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Icc x y)) (hpos : ∀ t ∈ Ioo x y, 0 ≤ f' t) :
    ∫⁻ t in Ioo x y, ENNReal.ofReal (f' t) = ENNReal.ofReal (f y - f x) := by
  rw [lintegral_Ioo_ofReal_eq hxy hf' hpos,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hcont hderiv
      (hf'.intervalIntegrable_of_Icc hxy)]

/-- Monotone convergence on `Ioi s`: a uniform bound on all `Ioo s R` bounds `Ioi s`. -/
lemma setLIntegral_Ioi_le {f : ℝ → ENNReal} {s : ℝ} {C : ENNReal}
    (h : ∀ R, s < R → ∫⁻ r in Ioo s R, f r ≤ C) : ∫⁻ r in Ioi s, f r ≤ C := by
  have hU : Ioi s = ⋃ n : ℕ, Ioo s (s + n + 1) := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (t - s)
      exact ⟨n, ht, by linarith⟩
    · rintro ⟨n, h1, -⟩
      exact h1
  rw [hU, setLIntegral_iUnion_of_directed]
  · refine iSup_le fun n => h _ ?_
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · refine Monotone.directed_le fun i j hij => Ioo_subset_Ioo_right ?_
    have : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    linarith

/-- Cauchy–Schwarz for derivatives: `(F β - F α)² ≤ (G β - G α) ∫_α^β F'² / G'`. -/
lemma sq_sub_le_of_hasDerivAt {F G u v : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hF : ∀ x ∈ Icc α β, HasDerivAt F (u x) x) (hG : ∀ x ∈ Icc α β, HasDerivAt G (v x) x)
    (hu : ContinuousOn u (Icc α β)) (hv : ContinuousOn v (Icc α β))
    (hv0 : ∀ x ∈ Icc α β, 0 ≤ v x) (huv : ∀ x ∈ Icc α β, v x = 0 → u x = 0) :
    ENNReal.ofReal ((F β - F α) ^ 2) ≤
      ENNReal.ofReal (G β - G α) * ∫⁻ x in Ioo α β, ENNReal.ofReal (u x ^ 2 / v x) := by
  have hFint : F β - F α = ∫ x in α..β, u x :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hF x (by rwa [uIcc_of_le hαβ] at hx))
      (hu.intervalIntegrable_of_Icc hαβ)).symm
  have hV : ENNReal.ofReal (G β - G α) = ∫⁻ x in Ioo α β, ENNReal.ofReal (v x) :=
    (lintegral_Ioo_ofReal_deriv hαβ (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
      (fun x hx => hG x (Ioo_subset_Icc_self hx)) hv
      (fun x hx => hv0 x (Ioo_subset_Icc_self hx))).symm
  have hX : ENNReal.ofReal (∫ x in α..β, |u x|) = ∫⁻ x in Ioo α β, ENNReal.ofReal |u x| :=
    (lintegral_Ioo_ofReal_eq hαβ hu.abs (fun x _ => abs_nonneg _)).symm
  have h1 : ENNReal.ofReal ((F β - F α) ^ 2) ≤ (∫⁻ x in Ioo α β, ENNReal.ofReal |u x|) ^ 2 := by
    rw [← hX, ← ENNReal.ofReal_pow
      (intervalIntegral.integral_nonneg hαβ fun x _ => abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [hFint, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (intervalIntegral.abs_integral_le_integral_abs hαβ) 2
  have hmu : AEMeasurable u (volume.restrict (Ioo α β)) :=
    (hu.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  have hmv : AEMeasurable v (volume.restrict (Ioo α β)) :=
    (hv.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo α β))
    Real.HolderConjugate.two_two (f := fun x => ENNReal.ofReal (√(v x)))
    (g := fun x => ENNReal.ofReal (|u x| / √(v x))) (by fun_prop) (by fun_prop)
  have hfg : ∫⁻ x in Ioo α β, ((fun x => ENNReal.ofReal (√(v x))) *
      (fun x => ENNReal.ofReal (|u x| / √(v x)))) x =
      ∫⁻ x in Ioo α β, ENNReal.ofReal |u x| := by
    refine setLIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    have hx' := Ioo_subset_Icc_self hx
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    rcases (hv0 x hx').eq_or_lt with h | h
    · rw [huv x hx' h.symm]; simp
    · have : 0 < √(v x) := Real.sqrt_pos.2 h
      field_simp
  have hf2 : ∫⁻ x in Ioo α β, ENNReal.ofReal (√(v x)) ^ (2:ℝ) =
      ∫⁻ x in Ioo α β, ENNReal.ofReal (v x) := by
    refine setLIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt (hv0 x (Ioo_subset_Icc_self hx))]
  have hg2 : ∫⁻ x in Ioo α β, ENNReal.ofReal (|u x| / √(v x)) ^ (2:ℝ) =
      ∫⁻ x in Ioo α β, ENNReal.ofReal (u x ^ 2 / v x) := by
    refine setLIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, div_pow,
      sq_abs, Real.sq_sqrt (hv0 x (Ioo_subset_Icc_self hx))]
  rw [hfg, hf2, hg2] at hH
  rw [hV]
  calc ENNReal.ofReal ((F β - F α) ^ 2) ≤ (∫⁻ x in Ioo α β, ENNReal.ofReal |u x|) ^ 2 := h1
    _ ≤ ((∫⁻ x in Ioo α β, ENNReal.ofReal (v x)) ^ (1/2:ℝ) *
        (∫⁻ x in Ioo α β, ENNReal.ofReal (u x ^ 2 / v x)) ^ (1/2:ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      norm_num

end BNT
