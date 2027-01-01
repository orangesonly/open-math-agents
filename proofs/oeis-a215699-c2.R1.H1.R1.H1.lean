import OMAReductions.R_oeis_a215699_c2_R1_H1_R1

-- Step oeis-a215699-c2.R1.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a215699_c2_R1_H1_R1.H1 := by
  intro b hb
  have hsq : b ^ 512 = (b ^ 256) * (b ^ 256) := by
    rw [← pow_add]
  have hBle : b ≤ b ^ 256 := Nat.le_self_pow (by decide) b
  rw [hsq]
  generalize b ^ 256 = B at *
  have hB : 2 ≤ B := by omega
  have hBB : B * 2 ≤ B * B := Nat.mul_le_mul_left B hB
  constructor
  · intro hN p hp hle hd
    rcases (Nat.dvd_prime hN).mp hd with h | h
    · exact hp.ne_one h
    · omega
  · intro h
    by_contra hn
    have hN0 : 0 < 1 + B * B := by omega
    have hp : (1 + B * B).minFac.Prime := Nat.minFac_prime (by omega)
    have hd := Nat.minFac_dvd (1 + B * B)
    have hs := Nat.minFac_sq_le_self hN0 hn
    apply h _ hp _ hd
    by_contra hle
    have hge : B + 1 ≤ (1 + B * B).minFac := by omega
    have hmul : (B + 1) * (B + 1) ≤ (1 + B * B).minFac * (1 + B * B).minFac :=
      Nat.mul_le_mul hge hge
    rw [pow_two] at hs
    have hexp : (B + 1) * (B + 1) = B * B + B + B + 1 := by ring
    omega
