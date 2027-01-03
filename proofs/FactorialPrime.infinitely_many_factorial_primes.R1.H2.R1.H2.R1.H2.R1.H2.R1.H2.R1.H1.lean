import OMAReductions.R_FactorialPrime_infinitely_many_factorial_primes_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step FactorialPrime.infinitely_many_factorial_primes.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction FactorialPrime.infinitely_many_factorial_primes.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)
-- H1 := ∀ (m : ℕ), m % 2 = 0 → m % 2 ≠ 0 → m % 2 ≠ 0 → m % 2 ≠ 0 → m % 2 ≠ 0 → ∃ N : ℕ, m ≤ (({p : ℕ | IsFactorialPrime p}) ∩ Set.Iio N).ncard

theorem OMA.solution : OMA.R_FactorialPrime_infinitely_many_factorial_primes_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m h1 h2
  exact absurd h1 h2
