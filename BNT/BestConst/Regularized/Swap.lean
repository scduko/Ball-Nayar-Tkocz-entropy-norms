/-
# Regularized pairs with the coordinates exchanged

If `(Z, Y)` is a regularized pair in the sense of `IsRegular`, so is `(Y, Z)`: the isotropic
Gaussian and the class of seeds are symmetric under exchanging the coordinates. The file also
records that the density of a regularized pair is continuous and positive
(`Prop51.isRegular_continuous`, `Prop51.isRegular_pos`).
-/
import BNT.RegularBasic

open MeasureTheory Real Set

namespace BNT

namespace Prop51

/-- Exchanging the coordinates of a seed. -/
theorem isSeed_swap {f₀ : ℝ × ℝ → ℝ} {R : ℝ} (hf₀ : IsSeed f₀ R) :
    IsSeed (fun x => f₀ x.swap) R where
  logConcave := by
    have := hf₀.logConcave.comp_linearMap ((LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ))
    convert this using 1
    funext x
    rfl
  even x := by simpa using hf₀.even x.swap
  integrable := by
    have h := hf₀.integrable
    rw [Measure.volume_eq_prod] at h ⊢
    exact h.swap
  integral_eq_one := by
    rw [Measure.volume_eq_prod, integral_prod_swap (fun x => f₀ x), ← Measure.volume_eq_prod]
    exact hf₀.integral_eq_one
  bdd := by
    obtain ⟨M, hM⟩ := hf₀.bdd
    exact ⟨M, fun x => hM x.swap⟩
  support x hx := (hf₀.support x.swap hx).symm

/-- Exchanging the coordinates commutes with the Gaussian regularization. -/
theorem gaussReg_swap (σ : ℝ) (f₀ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    gaussReg σ f₀ x.swap = gaussReg σ (fun x => f₀ x.swap) x := by
  simp only [gaussReg]
  rw [Measure.volume_eq_prod, ← integral_prod_swap
    (fun x' : ℝ × ℝ => f₀ x' * (gauss1 σ (x.swap.1 - x'.1) * gauss1 σ (x.swap.2 - x'.2)))]
  refine integral_congr_ae (ae_of_all _ fun x' => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

/-- If `(Z, Y)` is a regularized pair, so is `(Y, Z)`. -/
theorem isRegular_swap {F : ℝ × ℝ → ℝ} (hF : IsRegular F) : IsRegular (fun x => F x.swap) := by
  obtain ⟨f₀, R, σ, hσ, hs, rfl⟩ := hF
  exact ⟨fun x => f₀ x.swap, R, σ, hσ, isSeed_swap hs, funext fun x => gaussReg_swap σ f₀ x⟩

/-- The density of a regularized pair is continuous. -/
theorem isRegular_continuous {F : ℝ × ℝ → ℝ} (hF : IsRegular F) : Continuous F := by
  obtain ⟨f₀, R, σ, hσ, hs, rfl⟩ := hF
  exact hs.continuous_gaussReg hσ

/-- The density of a regularized pair is positive. -/
theorem isRegular_pos {F : ℝ × ℝ → ℝ} (hF : IsRegular F) (x : ℝ × ℝ) : 0 < F x := by
  obtain ⟨f₀, R, σ, hσ, hs, rfl⟩ := hF
  exact hs.gaussReg_pos hσ x

end Prop51

end BNT
