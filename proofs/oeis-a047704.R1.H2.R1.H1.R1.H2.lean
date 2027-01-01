import OMAReductions.R_oeis_a047704_R1_H2_R1_H1_R1

-- Step oeis-a047704.R1.H2.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open OMA.S_oeis_a047704

theorem OMA.solution : OMA.R_oeis_a047704_R1_H2_R1_H1_R1.H2 := by
  intro c t x y ht
  have hA : 0 < 4*c+t := by omega
  have hB : 0 < 4*c-t := by omega
  have hid : (4*c+t)^3 + (4*c-t)^3 = 8*(16*c^3 + 3*c*t^2) := by
    have htz : t ≤ 4*c := le_of_lt ht
    zify [htz]
    ring
  have hall : 8*(x^3 + y^3 + 16*c^3 + 3*c*t^2) =
      (2*x)^3 + (2*y)^3 + (4*c+t)^3 + (4*c-t)^3 := by
    rw [add_assoc ((2*x)^3 + (2*y)^3), hid]
    ring
  by_cases hx : x = 0
  · by_cases hy : y = 0
    · subst x; subst y
      refine ⟨2, by norm_num, by norm_num, ![4*c+t, 4*c-t], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hA, hB]
      · simp [Fin.sum_univ_two]
        omega
    · subst x
      refine ⟨3, by norm_num, by norm_num, ![2*y, 4*c+t, 4*c-t], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hA, hB]; omega
      · simp [Fin.sum_univ_three]
        simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hall
        omega
  · by_cases hy : y = 0
    · subst y
      refine ⟨3, by norm_num, by norm_num, ![2*x, 4*c+t, 4*c-t], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hA, hB]; omega
      · simp [Fin.sum_univ_three]
        simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hall
        omega
    · refine ⟨4, by norm_num, by norm_num, ![2*x, 2*y, 4*c+t, 4*c-t], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [hA, hB] <;> omega
      · simp [Fin.sum_univ_four]
        omega
