import OMAReductions.R_oeis_a351458_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a351458.R1.H2.R1.H1.R1.H1.R1.H3
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a351458_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro p t hp hp3 ht hts
  set k := p / 3 with hk
  have hpk : p = 3*k+1 := by omega
  have hL : (p^2+p+1)/3 = 3*(k*(k+1))+1 := by
    have : p^2+p+1 = 3*(3*(k*(k+1))+1) := by rw [hpk]; ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  have heven : 2 ∣ k*(k+1) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · apply dvd_mul_of_dvd_right
      apply Nat.dvd_of_mod_eq_zero
      omega
  by_contra hnot
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd ((p^2+p+1)/3) (2*p*t) ≠ 1 from hnot)
  have hqL : q ∣ (p^2+p+1)/3 := dvd_trans hqd (Nat.gcd_dvd_left _ _)
  have hqr : q ∣ 2*p*t := dvd_trans hqd (Nat.gcd_dvd_right _ _)
  have hqdvd : q ∣ p^2+p+1 := by
    have h3 : 3 ∣ p^2+p+1 := by
      refine ⟨3*(k*(k+1))+1, ?_⟩
      rw [hpk]; ring
    have : p^2+p+1 = 3*((p^2+p+1)/3) := (Nat.mul_div_cancel' h3).symm
    rw [this]
    exact dvd_mul_of_dvd_right hqL _
  rcases hq.dvd_mul.mp hqr with h | hqt
  · rcases hq.dvd_mul.mp h with hq2 | hqp
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
      subst q
      rw [hL] at hqL
      obtain ⟨a,ha⟩ := heven
      obtain ⟨b,hb⟩ := hqL
      rw [ha] at hb
      omega
    · have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      subst q
      have h1 : p ∣ p^2+p := dvd_add (dvd_pow_self p (by norm_num)) (dvd_refl p)
      have : p ∣ 1 := (Nat.dvd_add_right h1).mp hqdvd
      exact hp.not_dvd_one this
  · have hq3 : q % 3 = 2 := hts q (Nat.mem_primeFactors.mpr ⟨hq,hqt,ht.ne'⟩)
    haveI : Fact q.Prime := ⟨hq⟩
    have hz : (p : ZMod q)^2 + (p : ZMod q) + 1 = 0 := by
      have := (ZMod.natCast_eq_zero_iff (p^2+p+1) q).mpr hqdvd
      push_cast at this
      exact this
    have hcube : (p : ZMod q)^3 = 1 := by
      have : (p : ZMod q)^3 - 1 = ((p : ZMod q)-1)*((p : ZMod q)^2+(p : ZMod q)+1) := by ring
      rw [hz, mul_zero] at this
      exact sub_eq_zero.mp this
    have hne1 : (p : ZMod q) ≠ 1 := by
      intro h
      rw [h] at hz
      have h30 : ((3 : ℕ) : ZMod q) = 0 := by
        norm_num at hz ⊢
        exact hz
      have hd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h30
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd3
      omega
    have hne0 : (p : ZMod q) ≠ 0 := by
      intro h
      rw [h] at hcube
      norm_num at hcube
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hord : orderOf (p : ZMod q) = 3 := orderOf_eq_prime hcube hne1
    have hd : 3 ∣ q-1 := by
      rw [← hord]
      exact ZMod.orderOf_dvd_card_sub_one hne0
    have := hq.two_le
    omega
