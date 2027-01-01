import OMAReductions.R_oeis_a352478_R2_H1_R1

-- Step oeis-a352478.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a352478.R2.H1.R1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open Matrix

theorem OMA.solution : OMA.R_oeis_a352478_R2_H1_R1.H1 := by
  intro n h A Q U V hA hUV hQU
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAu
  have key : Q * (U * A⁻¹) = U := by
    rw [← Matrix.mul_assoc, hQU, Matrix.mul_assoc, hAA, Matrix.mul_one]
  have hr : Q * (U * A⁻¹ * V) = 1 := by
    rw [← Matrix.mul_assoc, key, hUV]
  have hdet : Q.det ≠ 0 := by
    intro hz
    have := congrArg Matrix.det hr
    rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  refine ⟨hdet, ?_⟩
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdet
  calc
    U * A⁻¹ = (Q⁻¹ * Q) * (U * A⁻¹) := by
      rw [Matrix.nonsing_inv_mul Q hQu, Matrix.one_mul]
    _ = Q⁻¹ * (Q * (U * A⁻¹)) := Matrix.mul_assoc _ _ _
    _ = Q⁻¹ * U := by rw [key]
