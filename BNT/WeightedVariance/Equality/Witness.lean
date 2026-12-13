/-
# Lemma 3.1 in the paper's form: the hypotheses are satisfiable

The hypotheses `Hyp p m` of Lemma 3.1 hold for the standard Gaussian density `p` and
`m(z) = z`; here `a(z) = z`.
-/
import BNT.WeightedVariance.Equality.Defs
import BNT.RegularBasic.LogConcave

open MeasureTheory Real Set
open scoped ContDiff

namespace BNT

namespace Lemma31

lemma logSlope_gauss1_one (z : ℝ) : logSlope (gauss1 1) z = z := by
  have hp := (gauss1_pos one_pos z).ne'
  unfold logSlope
  rw [(hasDerivAt_gauss1 1 z).deriv]
  field_simp

/-- The hypotheses of Lemma 3.1 hold for the standard Gaussian density and `m(z) = z`. -/
theorem hyp_gauss : Hyp (gauss1 1) (fun z => z) where
  p_smooth := contDiff_infty.2 fun n => contDiff_gauss1 1 n
  p_pos := gauss1_pos one_pos
  p_even := gauss1_neg 1
  p_logConcave := isLogConcave_gauss1 one_pos
  p_integrable := by simpa using integrable_pow_mul_gauss1 one_pos 0
  p_integral := by simpa using integral_gauss1_sub one_pos 0
  a_pos := fun r hr => by rwa [logSlope_gauss1_one]
  a_growth := ⟨1, 1, fun z => by rw [logSlope_gauss1_one]; linarith [abs_nonneg z]⟩
  m_smooth := contDiff_id
  m_odd := fun _ => rfl
  m_growth := ⟨1, 1, fun z => by linarith [abs_nonneg z]⟩
  m'_growth := ⟨1, 0, fun z => by simp⟩

end Lemma31

end BNT
