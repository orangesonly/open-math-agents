import OMAReductions.R_Dickson_infinite_sexy_primes_R3_H1_R3

-- Step Dickson.infinite_sexy_primes.R3.H1.R3.H2: hypothesis H2 of reduction Dickson.infinite_sexy_primes.R3.H1.R3
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)
-- H2 := ∀ S : Set ℕ, S.Infinite → ((fun k : ℕ => 6 * k + 5) '' S).Infinite

theorem OMA.solution : OMA.R_Dickson_infinite_sexy_primes_R3_H1_R3.H2 := by
  intro S hS
  apply hS.image
  intro a _ b _ h
  dsimp only at h
  omega
