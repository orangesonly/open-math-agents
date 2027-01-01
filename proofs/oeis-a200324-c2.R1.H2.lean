import OMAReductions.R_oeis_a200324_c2_R1

-- Step oeis-a200324-c2.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open OMA.S_oeis_a200324_c2

theorem OMA.solution : OMA.R_oeis_a200324_c2_R1.H2 := by
  intro n m q hlo hpq hqu hq
  have hp : Nat.Prime (prime n) := Nat.prime_nth_prime n
  have hcount : Nat.count Nat.Prime (prime n) = n :=
    Nat.count_nth_of_infinite Nat.infinite_setOf_prime n
  have hlt : Nat.count Nat.Prime (prime n) < Nat.count Nat.Prime q := by
    have h1 : Nat.count Nat.Prime (prime n + 1) =
        Nat.count Nat.Prime (prime n) + 1 := Nat.count_succ_eq_succ_count hp
    have h2 := Nat.count_monotone Nat.Prime (show prime n + 1 ≤ q by omega)
    omega
  have hnext : prime (n + 1) ≤ q := by
    have hmono := (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone
      (show n + 1 ≤ Nat.count Nat.Prime q by omega)
    rw [Nat.nth_count hq] at hmono
    exact hmono
  have hbound : (prime (n + 1) : ℝ) ≤ (prime n : ℝ) + 2 * (m : ℝ) := by
    exact_mod_cast (hnext.trans hqu)
  have hx : 5 * (m : ℝ) ≤ Real.sqrt (prime n : ℝ) := by
    have h : (5 * (m : ℝ)) ^ 2 ≤ (prime n : ℝ) := by exact_mod_cast hlo
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by positivity)] at this
  have hx2 : Real.sqrt (prime n : ℝ) ^ 2 = (prime n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hy : Real.sqrt (prime (n + 1) : ℝ) < Real.sqrt (prime n : ℝ) + 1 / 5 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  unfold a
  have hfloor : ⌊(10 : ℝ) * (Real.sqrt (prime (n + 1) : ℝ) - Real.sqrt (prime n : ℝ))⌋ < 2 := by
    rw [Int.floor_lt]
    push_cast
    linarith
  omega
