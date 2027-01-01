import OMAReductions.R_oeis_a200324_c2_R1

-- Step oeis-a200324-c2.R1.H3
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open OMA.S_oeis_a200324_c2 Filter

theorem OMA.solution : OMA.R_oeis_a200324_c2_R1.H3 := by
  intro M
  rw [Filter.eventually_atTop]
  refine ⟨(5 * M) ^ 2, ?_⟩
  intro n hn
  have hge : n + 2 ≤ prime n := Nat.add_two_le_nth_prime n
  have hp : (5 * M) ^ 2 ≤ prime n := by omega
  refine ⟨Nat.sqrt (prime n) / 5, ?_, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr
    have : 5 * M ≤ Nat.sqrt (prime n) := Nat.le_sqrt'.mpr hp
    omega
  · have h1 : 5 * (Nat.sqrt (prime n) / 5) ≤ Nat.sqrt (prime n) :=
      Nat.mul_div_le _ _
    have h2 := Nat.pow_le_pow_left h1 2
    exact h2.trans (Nat.sqrt_le' _)
  · have h1 : Nat.sqrt (prime n) < 5 * (Nat.sqrt (prime n) / 5 + 1) :=
      Nat.lt_mul_div_succ _ (by decide)
    have h2 : Nat.sqrt (prime n) + 1 ≤ 5 * (Nat.sqrt (prime n) / 5 + 1) := h1
    have h3 := Nat.pow_le_pow_left h2 2
    exact lt_of_lt_of_le (Nat.lt_succ_sqrt' _) h3
