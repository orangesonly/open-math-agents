import OMAReductions.R_oeis_a220814_R1_H1_R1

-- Step oeis-a220814.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a220814_R1_H1_R1.H2 := by

  intro m hm h1 h2
  set p := m.minFac with hpdef
  set q := m / p with hqdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hmul : p * q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hqpos : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hm0 : m = 0 := by rw [← hmul, hz, mul_zero]
    clear hqdef hpdef
    omega
  have hp1 : 1 < p := hp.one_lt
  have hq1 : q ≠ 1 := by
    intro h
    rw [h, mul_one] at hmul
    have : p ^ 4 < p ^ 9 := Nat.pow_lt_pow_right hp1 (by decide)
    rw [← hmul] at h2
    omega
  have hq2 : 2 ≤ q := by omega
  have hqp : q.Prime := by
    by_contra hn
    have hmin : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hq1).two_le
      ((Nat.minFac_dvd q).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd m)))
    have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hn
    have hpq : p ^ 2 ≤ q := (Nat.pow_le_pow_left hmin 2).trans hsq
    have hm3 : p ^ 3 ≤ m := by
      calc
        p ^ 3 = p * p ^ 2 := by ring
        _ ≤ p * q := Nat.mul_le_mul_left p hpq
        _ = m := hmul
    have h9 : p ^ 9 ≤ m ^ 3 := by
      calc
        p ^ 9 = (p ^ 3) ^ 3 := by ring
        _ ≤ m ^ 3 := Nat.pow_le_pow_left hm3 3
    have h89 : p ^ 8 < p ^ 9 := Nat.pow_lt_pow_right hp1 (by decide)
    omega
  refine ⟨p,q,hp,hqp,hmul,?_,?_⟩
  · rw [← hmul] at h1
    have hh : p ^ 3 * q ^ 3 < p ^ 3 * p ^ 5 := by
      calc
        p ^ 3 * q ^ 3 = (p * q) ^ 3 := by ring
        _ < p ^ 8 := h1
        _ = p ^ 3 * p ^ 5 := by ring
    exact Nat.lt_of_mul_lt_mul_left hh
  · rw [← hmul] at h2
    have hh : p ^ 4 * p ^ 5 ≤ p ^ 4 * q ^ 4 := by
      calc
        p ^ 4 * p ^ 5 = p ^ 9 := by ring
        _ ≤ (p * q) ^ 4 := h2
        _ = p ^ 4 * q ^ 4 := by ring
    exact Nat.le_of_mul_le_mul_left hh (pow_pos hp.pos 4)
