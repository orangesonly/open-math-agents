import OMAReductions.R_oeis_a260411_R1_H1_R1

-- Step oeis-a260411.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a260411_R1_H1_R1.H2 := by
  intro P h1 hp hmul m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hs
    have hm0 : m ≠ 0 := by
      intro h
      subst h
      norm_num at hm
    by_cases h_one : m = 1
    · subst h_one
      exact h1
    by_cases hprime : m.Prime
    · exact hp m hprime hm
    let p := m.minFac
    have hpp : p.Prime := Nat.minFac_prime h_one
    have hpd : p ∣ m := Nat.minFac_dvd m
    have hsq : p ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hprime
    have hpres : p % 8 = 1 ∨ p % 8 = 3 := hs p hpp hpd hsq
    let b := m / p
    have hmb : p * b = m := Nat.mul_div_cancel' hpd
    have hp2 : 2 ≤ p := hpp.two_le
    have hb0 : b ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmb
      exact hm0 hmb.symm
    have hblt : b < m := by
      have : 2 * b ≤ p * b := Nat.mul_le_mul_right b hp2
      omega
    have hbres : b % 8 = 1 ∨ b % 8 = 3 := by
      have hmod : (p % 8) * (b % 8) % 8 = m % 8 := by
        rw [← Nat.mul_mod, hmb]
      have hl : b % 8 < 8 := Nat.mod_lt _ (by decide)
      rcases hpres with h | h <;> rw [h] at hmod <;>
        interval_cases hb : b % 8 <;> omega
    apply (show P (p * b) from ?_) |> fun h => hmb ▸ h
    apply hmul
    · exact hp p hpp hpres
    · apply ih b hblt hbres
      intro q hq hqd hqs
      apply hs q hq (hqd.trans ⟨p, by rw [mul_comm, hmb]⟩)
      omega
