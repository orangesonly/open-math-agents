import OMAReductions.R_oeis_a212490_R1_H2_R1

-- Step oeis-a212490.R1.H2.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

namespace A212490H2

open ArithmeticFunction

lemma pair_dvd (p : ℕ) (k : ℕ) :
    (p + 1) ∣ ∑ i ∈ Finset.range (2 * k), p ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    apply dvd_add ih
    refine ⟨p ^ (2 * k), ?_⟩
    simp only [pow_succ]
    ring

lemma geom (p k : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ i ∈ Finset.range k, p ^ i) = p ^ k - 1 := by
  rw [mul_comm]; exact geom_sum_mul_of_one_le hp k

end A212490H2

open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a212490_R1_H2_R1.H2 := by
  intro p k m hp hp4 hcop hm hperf
  let S := ∑ i ∈ Finset.range (4 * k + 2), p ^ i
  have hpos : 0 < p ^ (4 * k + 1) * m ^ 2 := hperf.2
  have hm0 : 0 < m := by
    by_contra h
    have : m = 0 := by omega
    subst this
    simp at hpos
  have hcop' : (p ^ (4 * k + 1)).Coprime (m ^ 2) := (hcop.pow_left _).pow_right _
  have hmul : sigma 1 (p ^ (4 * k + 1) * m ^ 2) =
      sigma 1 (p ^ (4 * k + 1)) * sigma 1 (m ^ 2) :=
    isMultiplicative_sigma.map_mul_of_coprime hcop'
  have hsum : S * sigma 1 (m ^ 2) = 2 * (p ^ (4 * k + 1) * m ^ 2) := by
    have h := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
    rw [← sigma_one_apply, hmul, sigma_one_apply_prime_pow hp] at h
    simpa [S, show 4 * k + 1 + 1 = 4 * k + 2 by omega] using h
  have hSmod : S % p = 1 % p := by
    have h : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), p ^ i) % p = 1 % p := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih]
        simp [pow_succ]
    exact h (4 * k + 1)
  have hpS : ¬ p ∣ S := by
    intro hd
    have h0 := Nat.mod_eq_zero_of_dvd hd
    have : p > 1 := hp.one_lt
    rw [Nat.mod_eq_of_lt this] at hSmod
    omega
  have hcopS : (p ^ (4 * k + 1)).Coprime S :=
    ((hp.coprime_iff_not_dvd).mpr hpS).pow_left _
  have hdvd : p ^ (4 * k + 1) ∣ S * sigma 1 (m ^ 2) := by
    rw [hsum]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨c, hc⟩ := hcopS.dvd_of_dvd_mul_left hdvd
  have hcancel : S * c = 2 * m ^ 2 := by
    have hpwr : 0 < p ^ (4 * k + 1) := pow_pos hp.pos _
    apply Nat.eq_of_mul_eq_mul_left hpwr
    calc
      p ^ (4 * k + 1) * (S * c) = S * sigma 1 (m ^ 2) := by rw [hc]; ring
      _ = 2 * (p ^ (4 * k + 1) * m ^ 2) := hsum
      _ = p ^ (4 * k + 1) * (2 * m ^ 2) := by ring
  have hpair : (p + 1) ∣ S := by
    dsimp [S]
    rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring]
    exact A212490H2.pair_dvd p (2 * k + 1)
  have hpodd : Odd p := by
    rw [Nat.odd_iff]
    omega
  have hpeven : 2 ∣ p + 1 := by
    obtain ⟨t, ht⟩ := hpodd
    exact ⟨t + 1, by omega⟩
  obtain ⟨u, hu⟩ := hpeven.trans hpair
  have huc : u * c = m ^ 2 := by
    rw [hu] at hcancel
    nlinarith
  have hm2odd : Odd (m ^ 2) := hm.pow
  have hcodd : Odd c := by
    rw [← huc] at hm2odd
    exact (Nat.odd_mul.mp hm2odd).2
  refine ⟨c, hcodd, ⟨u, by rw [← huc, mul_comm]⟩, ?_, hc, ?_⟩
  · change (p + 1) * c ∣ 2 * m ^ 2
    rw [← hcancel]
    exact mul_dvd_mul_right hpair c
  · have hg := A212490H2.geom p (4 * k + 2) hp.one_lt.le
    change (p - 1) * S = p ^ (4 * k + 2) - 1 at hg
    change (p ^ (4 * k + 2) - 1) * c = 2 * (p - 1) * m ^ 2
    rw [← hg]
    calc
      (p - 1) * S * c = (p - 1) * (S * c) := by ring
      _ = (p - 1) * (2 * m ^ 2) := by rw [hcancel]
      _ = 2 * (p - 1) * m ^ 2 := by ring
