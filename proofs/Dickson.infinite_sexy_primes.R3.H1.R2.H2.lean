import OMAReductions.R_Dickson_infinite_sexy_primes_R3_H1_R2

-- Step Dickson.infinite_sexy_primes.R3.H1.R2.H2: hypothesis H2 of reduction Dickson.infinite_sexy_primes.R3.H1.R2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)
-- H2 := ∀ f : ℕ → ℕ, StrictMono f → (Set.range f).Infinite

theorem OMA.solution : OMA.R_Dickson_infinite_sexy_primes_R3_H1_R2.H2 := by
  intro f hf
  exact Set.infinite_range_of_injective hf.injective
