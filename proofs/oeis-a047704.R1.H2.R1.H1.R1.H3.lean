import OMAReductions.R_oeis_a047704_R1_H2_R1_H1_R1

-- Step oeis-a047704.R1.H2.R1.H1.R1.H3
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open OMA.S_oeis_a047704

theorem OMA.solution : OMA.R_oeis_a047704_R1_H2_R1_H1_R1.H3 := by
  intro N p q a b ha hb h
  let v : Fin 4 → ℕ :=
    ![2 * p + 1 + 2 * a, 2 * p + 1 - 2 * a,
      2 * q + 1 + 2 * b, 2 * q + 1 - 2 * b]
  refine ⟨v, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp [v] <;> omega
  · simp [v, Fin.sum_univ_succ]
    have hA : 2 * a ≤ 2 * p + 1 := by omega
    have hB : 2 * b ≤ 2 * q + 1 := by omega
    apply (Nat.cast_injective (R := ℤ))
    push_cast [Nat.cast_sub hA, Nat.cast_sub hB]
    have hz : 4 * (N : ℤ) =
        (2 * (p : ℤ) + 1) ^ 3 + (2 * (q : ℤ) + 1) ^ 3 +
        12 * ((2 * (p : ℤ) + 1) * (a : ℤ) ^ 2 +
              (2 * (q : ℤ) + 1) * (b : ℤ) ^ 2) := by exact_mod_cast h
    linear_combination 2 * hz
