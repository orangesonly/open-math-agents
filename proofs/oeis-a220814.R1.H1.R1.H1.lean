import OMAReductions.R_oeis_a220814_R1_H1_R1

-- Step oeis-a220814.R1.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a220814_R1_H1_R1.H1 := by

  intro a b ha hb hcond d hd hda hdb
  dsimp only at hcond
  by_contra hne
  obtain ⟨a1, rfl⟩ := hda
  obtain ⟨b1, rfl⟩ := hdb
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hd3 : 3 ≤ d := by
    obtain ⟨t,ht⟩ := hd
    omega
  have ha1 : 1 ≤ a1 := by
    by_contra h
    have : a1 = 0 := by omega
    subst this
    simp at ha
  have hb1 : 1 ≤ b1 := by
    by_contra h
    have : b1 = 0 := by omega
    subst this
    simp at hb
  set v := 2 ^ a1 * 3 ^ b1 with hv
  have hv6 : 6 ≤ v := by
    have h2 : 2 ≤ 2 ^ a1 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a1 := Nat.pow_le_pow_right (by norm_num) ha1
    have h3 : 3 ≤ 3 ^ b1 := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ b1 := Nat.pow_le_pow_right (by norm_num) hb1
    exact Nat.mul_le_mul h2 h3
  set m := 2 ^ (d * a1) * 3 ^ (d * b1) + 1 with hm
  have hmv : m = v ^ d + 1 := by
    rw [hm, hv, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a1 d, Nat.mul_comm b1 d]
  have hdiv : v + 1 ∣ m := by
    rw [hmv]
    simpa using hd.nat_add_dvd_pow_add_pow (x := v) (y := 1)
  have hmin : m.minFac ≤ v + 1 := Nat.minFac_le_of_dvd (by omega) hdiv
  have hcube : v ^ 3 + 1 ≤ m := by
    rw [hmv]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hd3) 1
  have hlin : 6 * (v + 1) ≤ 7 * v := by omega
  have hpow : 6 ^ 8 * (v + 1) ^ 8 ≤ 7 ^ 8 * v ^ 8 := by
    simpa only [mul_pow] using Nat.pow_le_pow_left hlin 8
  have hnum : 7 ^ 8 ≤ 6 ^ 8 * v := by
    have : 6 ^ 8 * 6 ≤ 6 ^ 8 * v := Nat.mul_le_mul_left _ hv6
    norm_num at this ⊢
    omega
  have hmain : (v + 1) ^ 8 ≤ v ^ 9 := by
    apply Nat.le_of_mul_le_mul_left (c := 6 ^ 8) ?_ (by norm_num)
    calc
      6 ^ 8 * (v + 1) ^ 8 ≤ 7 ^ 8 * v ^ 8 := hpow
      _ ≤ (6 ^ 8 * v) * v ^ 8 := Nat.mul_le_mul_right _ hnum
      _ = 6 ^ 8 * v ^ 9 := by ring
  have hcontra : m.minFac ^ 8 ≤ m ^ 3 := by
    calc
      m.minFac ^ 8 ≤ (v + 1) ^ 8 := Nat.pow_le_pow_left hmin 8
      _ ≤ v ^ 9 := hmain
      _ = (v ^ 3) ^ 3 := by ring
      _ ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
  exact (not_lt_of_ge hcontra) hcond
