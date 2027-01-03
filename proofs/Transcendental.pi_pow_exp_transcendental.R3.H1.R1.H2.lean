import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R3_H1_R1

-- Step Transcendental.pi_pow_exp_transcendental.R3.H1.R1.H2: hypothesis H2 of reduction Transcendental.pi_pow_exp_transcendental.R3.H1.R1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)
-- H2 := ∀ (x : ℝ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree = 0 → Polynomial.aeval x P ≠ 0

theorem OMA.solution : OMA.R_Transcendental_pi_pow_exp_transcendental_R3_H1_R1.H2 := by
  intro x P hP hdeg hz
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  rw [hC] at hz
  simp only [Polynomial.aeval_C] at hz
  have hc : P.coeff 0 = 0 := by
    apply (Int.cast_injective (α := ℝ))
    simpa using hz
  apply hP
  rw [hC, hc, map_zero]
