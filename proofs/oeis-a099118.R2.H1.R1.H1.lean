import OMAReductions.R_oeis_a099118_R2_H1_R1

-- Step oeis-a099118.R2.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open Finset

theorem OMA.solution : OMA.R_oeis_a099118_R2_H1_R1.H1 := by
  intro p q hp hq hne
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 ≤ q := hq.pos
  have hpq : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
  let f := fun k => (p * q - 1) / p ^ k
  let g := fun k => q / p ^ k
  have hfirst : f 1 = q - 1 := by
    dsimp [f]
    have hrepr : p * q - 1 = p * (q - 1) + (p - 1) := by
      have h2 : q - 1 + 1 = q := Nat.sub_add_cancel hq1
      have h1 : p * q - 1 + 1 = p * q := Nat.sub_add_cancel hpq
      apply Nat.add_right_cancel (m := 1)
      have : p * (q - 1) + (p - 1) + 1 = p * (q - 1) + p := by omega
      rw [h1, this]
      calc
        p * q = p * ((q - 1) + 1) := by rw [h2]
        _ = p * (q - 1) + p := by ring
    rw [hrepr, pow_one, Nat.mul_add_div hp.pos]
    have : (p - 1) / p = 0 := Nat.div_eq_of_lt (Nat.sub_lt hp.pos (by omega))
    omega
  have hshift : ∀ k : ℕ, 1 ≤ k → f (k + 1) = g k := by
    intro k hk
    dsimp [f, g]
    have hpk : 0 < p ^ k := pow_pos hp.pos _
    set a := q / p ^ k
    set b := q % p ^ k
    have hb : b < p ^ k := Nat.mod_lt _ hpk
    have hqeq : q = p ^ k * a + b := (Nat.div_add_mod q (p ^ k)).symm
    have hnot : ¬ p ^ k ∣ q := by
      intro hd
      have : p ∣ q := dvd_trans (dvd_pow_self p (by omega)) hd
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 this)
    have hbpos : 0 < b := Nat.pos_of_ne_zero (fun h => hnot (Nat.dvd_of_mod_eq_zero h))
    have hpow : p ^ (k + 1) = p * p ^ k := by ring
    have hrepr : p * q - 1 = p ^ (k + 1) * a + (p * b - 1) := by
      rw [hpow, hqeq]
      have hpb : 1 ≤ p * b := Nat.mul_pos hp.pos hbpos
      apply Nat.add_right_cancel (m := 1)
      have left : p * (p ^ k * a + b) - 1 + 1 = p * (p ^ k * a + b) := Nat.sub_add_cancel (by rw [← hqeq]; exact hpq)
      have right : p * b - 1 + 1 = p * b := Nat.sub_add_cancel hpb
      rw [left]
      have : p * (p ^ k) * a + (p * b - 1) + 1 = p * (p ^ k) * a + p * b := by omega
      rw [this]
      have hring : p * (p ^ k * a + b) = p * (p ^ k) * a + p * b := by ring
      exact hring
    rw [hrepr, Nat.mul_add_div (pow_pos hp.pos _)]
    have hlt : p * b - 1 < p ^ (k + 1) := by
      have hb1 : b + 1 ≤ p ^ k := hb
      have : p * b + 1 ≤ p * p ^ k := by
        have : p * (b + 1) ≤ p * p ^ k := Nat.mul_le_mul_left p hb1
        have : p * (b + 1) = p * b + p := by ring
        omega
      rw [hpow]
      omega
    rw [Nat.div_eq_of_lt hlt, add_zero]
  let L := Nat.log p (p * q - 1) + Nat.log p q + 3
  have hLdef : L = Nat.log p (p * q - 1) + Nat.log p q + 3 := rfl
  have hzero_f : ∀ k, L ≤ k → f k = 0 := by
    intro k hk
    dsimp [f]
    apply Nat.div_eq_of_lt
    have hlt : p * q - 1 < p ^ (Nat.log p (p * q - 1) + 1) :=
      Nat.lt_pow_succ_log_self hp1 _
    have : Nat.log p (p * q - 1) + 1 ≤ k := by omega
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right hp.pos this)
  have hzero_g : ∀ k, L ≤ k → g k = 0 := by
    intro k hk
    dsimp [g]
    apply Nat.div_eq_of_lt
    have hlt : q < p ^ (Nat.log p q + 1) := Nat.lt_pow_succ_log_self hp1 _
    have : Nat.log p q + 1 ≤ k := by omega
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right hp.pos this)
  have hf :
      (p * q - 1).factorial.factorization p = ∑ k ∈ Ico 1 L, f k := by
    rw [Nat.factorization_factorial hp (b := L) (by omega)]
  have hg :
      q.factorial.factorization p = ∑ k ∈ Ico 1 L, g k := by
    rw [Nat.factorization_factorial hp (b := L) (by omega)]
  rw [hf, hg]
  have hsplit : ∑ k ∈ Ico 1 L, f k = f 1 + ∑ k ∈ Ico 2 L, f k := by
    exact Finset.sum_eq_sum_Ico_succ_bot (by omega) f
  have hre : ∑ k ∈ Ico 2 L, f k = ∑ k ∈ Ico 1 (L - 1), g k := by
    refine Finset.sum_nbij' (fun k => k - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Ico] at hk ⊢
      omega
    · intro k hk
      simp only [mem_Ico] at hk ⊢
      omega
    · intro k hk
      simp only [mem_Ico] at hk
      omega
    · intro k hk
      simp only [mem_Ico] at hk
      omega
    · intro k hk
      simp only [mem_Ico] at hk
      have hs := hshift (k - 1) (by omega)
      have h1 : k - 1 + 1 = k := by omega
      simpa [h1] using hs
  have htail : ∑ k ∈ Ico 1 (L - 1), g k = ∑ k ∈ Ico 1 L, g k := by
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      simp only [mem_Ico] at hk ⊢
      omega
    · intro k hk hnot
      simp only [mem_Ico] at hk hnot
      have hkL : k = L - 1 := by omega
      rw [hkL]
      dsimp [g]
      apply Nat.div_eq_of_lt
      have hlt : q < p ^ (Nat.log p q + 1) := Nat.lt_pow_succ_log_self hp1 _
      have hle : Nat.log p q + 1 ≤ L - 1 := by omega
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right hp.pos hle)
  rw [hsplit, hre, htail, hfirst]
  omega
