import OMAReductions.R_oeis_a081978_R1

-- Step oeis-a081978.R1.H1: hypothesis H1 of reduction oeis-a081978.R1
-- Credit: @orangesonly
-- H1 := ∀ j : ℕ, 1 < j → j ≤ 10 → ∃ m : ℕ, 0 < m ∧ (Nat.divisors (tri m)).card = 2 * j

theorem OMA.solution : OMA.R_oeis_a081978_R1.H1 := by
  intro j h1 h2
  interval_cases j
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨7, by decide, by decide⟩
  · exact ⟨11, by decide, by decide⟩
  · exact ⟨31, by decide, by decide⟩
  · exact ⟨23, by decide, by decide⟩
  · refine ⟨127, by decide, ?_⟩
    have h : OMA.S_oeis_a081978.tri 127 = 64 * 127 := by
      norm_num [OMA.S_oeis_a081978.tri]
    rw [h, Nat.Coprime.card_divisors_mul (by norm_num)]
    decide
  · exact ⟨15, by decide, by decide⟩
  · exact ⟨24, by decide, by decide⟩
  · exact ⟨32, by decide, by decide⟩
