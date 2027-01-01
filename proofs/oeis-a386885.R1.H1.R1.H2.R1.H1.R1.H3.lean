import OMAReductions.R_oeis_a386885_R1_H1_R1_H2_R1_H1_R1

-- Step oeis-a386885.R1.H1.R1.H2.R1.H1.R1.H3
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

private lemma prod_split (a : ℕ) (u : ℕ → ℤ) (n : ℕ) :
    (∏ i ∈ Finset.range n, if u i % 2 = 0 then a else 6 * a + 2) =
      a ^ (n - ∑ i ∈ Finset.range n, (u i % 2).toNat) *
        (6 * a + 2) ^ (∑ i ∈ Finset.range n, (u i % 2).toNat) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ih]
    have hmod : u n % 2 = 0 ∨ u n % 2 = 1 := Int.emod_two_eq_zero_or_one (u n)
    rcases hmod with h | h
    · simp [h]
      have hk : (∑ i ∈ Finset.range n, (u i % 2).toNat) ≤ n := by
        have hle : ∀ i ∈ Finset.range n, (u i % 2).toNat ≤ 1 := by
          intro i hi
          have := Int.emod_lt_of_pos (u i) (by decide : (0 : ℤ) < 2)
          omega
        simpa using Finset.sum_le_sum hle
      have : n + 1 - ∑ i ∈ Finset.range n, (u i % 2).toNat =
          (n - ∑ i ∈ Finset.range n, (u i % 2).toNat) + 1 := by omega
      rw [this, pow_succ]
      ring
    · simp [h]
      have hk : (∑ i ∈ Finset.range n, (u i % 2).toNat) ≤ n := by
        have hle : ∀ i ∈ Finset.range n, (u i % 2).toNat ≤ 1 := by
          intro i hi
          have := Int.emod_lt_of_pos (u i) (by decide : (0 : ℤ) < 2)
          omega
        simpa using Finset.sum_le_sum hle
      rw [pow_succ]
      ring

theorem OMA.solution : OMA.R_oeis_a386885_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro a u n ha
  dsimp
  intro hlt
  rw [prod_split]
  let k := ∑ i ∈ Finset.range n, (u i % 2).toNat
  have hk : k ≤ n := by
    have hle : ∀ i ∈ Finset.range n, (u i % 2).toNat ≤ 1 := by
      intro i hi
      have := Int.emod_lt_of_pos (u i) (by decide : (0 : ℤ) < 2)
      omega
    simpa using Finset.sum_le_sum hle
  have hpow : (2 * a) ^ n = 2 ^ n * a ^ n := mul_pow 2 a n
  have hsplit : a ^ n = a ^ (n - k) * a ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hpow, hsplit]
  have hpos : 0 < a ^ (n - k) := pow_pos ha _
  have := Nat.mul_lt_mul_of_pos_left hlt hpos
  -- a^(n-k) * (6a+2)^k < a^(n-k) * (2^n * a^k)
  convert this using 1 <;> ring
