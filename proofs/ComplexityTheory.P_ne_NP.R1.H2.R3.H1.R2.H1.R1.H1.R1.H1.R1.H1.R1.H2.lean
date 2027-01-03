import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)
-- H2 := ∀ m : ℕ, (1 : ℚ) / (4 * (2 * (m : ℚ) + 1) ^ 3) ≤ 1 / (4 * (2 * (m : ℚ) + 1) ^ 2)

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro m
  apply div_le_div_of_nonneg_left
  · norm_num
  · positivity
  · have h1 : (1 : ℚ) ≤ 2 * (m : ℚ) + 1 := by
      have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      linarith
    have h2 : (2 * (m : ℚ) + 1) ^ 2 ≤ (2 * (m : ℚ) + 1) ^ 3 := by
      rw [pow_succ]
      nlinarith [sq_nonneg (2 * (m : ℚ) + 1)]
    linarith
