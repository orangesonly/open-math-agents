import OMAReductions.R_oeis_a215699_c2_R1_H1_R1

-- Step oeis-a215699-c2.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a215699_c2_R1_H1_R1.H2 := by
  intro b p hp hd
  by_cases h2 : p = 2
  · exact Or.inl h2
  right
  have : Fact p.Prime := ⟨hp⟩
  have hz : (1 : ZMod p) + (b : ZMod p) ^ 512 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (1 + b ^ 512) p).mpr hd
    simpa using this
  have hneg : (b : ZMod p) ^ 512 = -1 := by
    linear_combination hz
  have h1024 : (b : ZMod p) ^ (2 ^ 10) = 1 := by
    calc
      (b : ZMod p) ^ (2 ^ 10) = ((b : ZMod p) ^ 512) ^ 2 := by
        rw [← pow_mul]; norm_num
      _ = 1 := by rw [hneg]; norm_num
  have hnot : ¬ (b : ZMod p) ^ (2 ^ 9) = 1 := by
    intro he
    have he' : (b : ZMod p) ^ 512 = 1 := by simpa using he
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by
      have h : (1 : ZMod p) = -1 := he'.symm.trans hneg
      push_cast
      calc
        (2 : ZMod p) = 1 + 1 := by norm_num
        _ = 1 + -1 := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel 1
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    rcases (Nat.dvd_prime Nat.prime_two).mp this with h | h
    · exact hp.ne_one h
    · exact h2 h
  have hord : orderOf (b : ZMod p) = 2 ^ 10 :=
    orderOf_eq_prime_pow (p := 2) (n := 9) hnot h1024
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at h1024
    norm_num at h1024
  have hf := ZMod.pow_card_sub_one_eq_one hb0
  have := orderOf_dvd_of_pow_eq_one hf
  rw [hord] at this
  norm_num at this ⊢
  exact this
