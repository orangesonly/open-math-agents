import OMAReductions.R_oeis_a099119_R1_H2_R1_H2_R1

-- Step oeis-a099119.R1.H2.R1.H2.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a099119_R1_H2_R1_H2_R1.H1 := by
  intro P Q g x y F z hcop hP hQ hF
  by_cases hpq : P * Q = 0
  · rw [hpq, Nat.div_zero]
    exact dvd_zero z
  · have hPQ : P * Q ∣ g * x * y := by
      have hP' : P ∣ g * x * y := dvd_mul_of_dvd_left hP y
      have hQ' : Q ∣ g * x * y := by
        have hq : Q ∣ g * y * x := dvd_mul_of_dvd_left hQ x
        convert hq using 1
        ring
      exact hcop.mul_dvd_of_dvd_of_dvd hP' hQ'
    obtain ⟨t, ht⟩ := hPQ
    have hquot : F / (P * Q) = t * z := by
      rw [hF, ht, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hpq)]
    rw [hquot]
    exact dvd_mul_left z t
