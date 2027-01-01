import OMAReductions.R_oeis_a215962_R1_H1_R1

-- Step oeis-a215962.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a215962_R1_H1_R1.H2 := by
  intro b p hp hd
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · right
    haveI : Fact p.Prime := ⟨hp⟩
    have hb : (b : ZMod p) ≠ 0 := by
      intro hb0
      have hpb : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp hb0
      have : p ∣ b ^ 16384 := dvd_pow hpb (by decide)
      have : p ∣ 1 := by
        have := Nat.dvd_sub hd this
        simpa using this
      exact hp.not_dvd_one this
    have hpow : (b : ZMod p) ^ 16384 = -1 := by
      have hz : ((1 + b ^ 16384 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have : (1 : ZMod p) + (b : ZMod p) ^ 16384 = 0 := by
        simpa using hz
      linear_combination this
    have horder : orderOf (b : ZMod p) ∣ 32768 := by
      apply orderOf_dvd_of_pow_eq_one
      calc
        (b : ZMod p) ^ 32768 = ((b : ZMod p) ^ 16384) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hpow]
        _ = 1 := by norm_num
    have hnot : ¬ orderOf (b : ZMod p) ∣ 16384 := by
      intro h
      have := orderOf_dvd_iff_pow_eq_one.mp h
      rw [hpow] at this
      have h1 : (-1 : ZMod p) ≠ 1 := by
        intro hneg
        have : (2 : ZMod p) = 0 := by linear_combination -hneg
        have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using this)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      exact h1 this
    have hpow2 : ∃ k ≤ 15, orderOf (b : ZMod p) = 2 ^ k := by
      apply (Nat.dvd_prime_pow Nat.prime_two).mp
      convert horder using 1
      norm_num
    obtain ⟨k, hk_le, hk⟩ := hpow2
    have hk15 : 15 ≤ k := by
      by_contra hlt
      have hk' : k ≤ 14 := by omega
      apply hnot
      rw [hk]
      exact pow_dvd_pow 2 hk'
    have : 32768 ∣ orderOf (b : ZMod p) := by
      rw [hk]
      have : 32768 = 2 ^ 15 := by norm_num
      rw [this]
      exact pow_dvd_pow 2 hk15
    have hdiv : orderOf (b : ZMod p) ∣ p - 1 := by
      have := ZMod.orderOf_dvd_card_sub_one hb
      simpa [ZMod.card] using this
    exact this.trans hdiv
