import OMAReductions.R_oeis_a253646_R1_H1_R2

-- Step oeis-a253646.R1.H1.R2.H3
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a253646_R1_H1_R2.H3 := by
  intro n hn
  have hn' : n = 10 * (n / 10) + 5 := by omega
  set k := n / 10
  rw [hn']
  have hpow : (10 * k + 5) ^ 4 = 625 * (2 * k + 1) ^ 4 := by ring
  rw [hpow]
  have hodd : (2 * k + 1) % 2 = 1 := by omega
  have h4 : (2 * k + 1) ^ 4 % 16 = 1 := by
    have hsq : ∀ m : ℕ, m % 2 = 1 → m ^ 2 % 8 = 1 := by
      intro m hm
      obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
      have : (2 * t + 1) ^ 2 = 4 * t * (t + 1) + 1 := by ring
      rw [this]
      have he : Even (t * (t + 1)) := Nat.even_mul_succ_self t
      obtain ⟨u, hu⟩ := he
      have : 4 * t * (t + 1) = 8 * u := by rw [mul_assoc, hu]; ring
      omega
    have := hsq (2 * k + 1) hodd
    -- square of something ≡ 1 mod 8 is ≡ 1 mod 16
    obtain ⟨t, ht⟩ : ∃ t, (2 * k + 1) ^ 2 = 8 * t + 1 := ⟨((2 * k + 1) ^ 2) / 8, by omega⟩
    have hpow4 : (2 * k + 1) ^ 4 = ((2 * k + 1) ^ 2) ^ 2 := by ring
    rw [hpow4, ht]
    have hexp : (8 * t + 1) ^ 2 = 64 * t ^ 2 + 16 * t + 1 := by ring
    rw [hexp]
    omega
  obtain ⟨t, ht⟩ : ∃ t, (2 * k + 1) ^ 4 = 16 * t + 1 := ⟨((2 * k + 1) ^ 4) / 16, by omega⟩
  rw [ht]
  omega
