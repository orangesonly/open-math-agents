import OMAReductions.R_oeis_a069051_R3
import Mathlib

/-!
# Classification of integers n > 1 with n(n - 1) | b^n - b for all b

For any n > 1 such that b^n ≡ b (mod (n - 1) * n) for all b : ℤ, every prime p dividing
(n - 1) * n satisfies ¬ p^2 ∣ (n - 1) * n and p - 1 ∣ n - 1. Applying the least-prime-factor
criterion to m = n - 1 forces m ∈ {1, 2, 6, 42, 1806}, and m = 1806 is ruled out because
13 ∣ 1807 while 12 ∤ 1806. Thus n ∈ {2, 3, 7, 43}.
-/

private lemma not_sq_dvd_of_modEq {n p : ℕ} (hn : 1 < n)
    (h : ∀ b : ℤ, b ^ n ≡ b [ZMOD (((n - 1) * n : ℕ) : ℤ)])
    (hp : p.Prime) : ¬ p * p ∣ (n - 1) * n := by
  intro hdvd
  have hmod := Int.modEq_iff_dvd.mp (h (p : ℤ))
  have hpp : ((p * p : ℕ) : ℤ) ∣ (p : ℤ) ^ n - (p : ℤ) := by
    have h1 : ((p * p : ℕ) : ℤ) ∣ (((n - 1) * n : ℕ) : ℤ) := by exact_mod_cast hdvd
    have h2 : (((n - 1) * n : ℕ) : ℤ) ∣ (p : ℤ) ^ n - (p : ℤ) := by
      obtain ⟨k, hk⟩ := hmod
      exact ⟨-k, by linarith⟩
    exact dvd_trans h1 h2
  have hpow : (p : ℤ) ^ n - (p : ℤ) = (p : ℤ) * ((p : ℤ) ^ (n - 1) - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  rw [hpow, Nat.cast_mul] at hpp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd1 : (p : ℤ) ∣ (p : ℤ) ^ (n - 1) - 1 :=
    (mul_dvd_mul_iff_left hp0).mp hpp
  have hd2 : (p : ℤ) ∣ (p : ℤ) ^ (n - 1) := dvd_pow_self _ (by omega)
  have hd3 : (p : ℤ) ∣ 1 := by
    have := dvd_sub hd2 hd1
    simpa using this
  have hle : p ≤ 1 := by
    have : (p : ℤ).natAbs ∣ (1 : ℤ).natAbs := Int.natAbs_dvd_natAbs.mpr hd3
    simpa using Nat.le_of_dvd one_pos this
  exact absurd hle (not_le_of_gt hp.one_lt)

private lemma pred_dvd_of_modEq {n p : ℕ} (hn : 1 < n)
    (h : ∀ b : ℤ, b ^ n ≡ b [ZMOD (((n - 1) * n : ℕ) : ℤ)])
    (hp : p.Prime) (hpd : p ∣ (n - 1) * n) : p - 1 ∣ n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let b : ℤ := ((g : ZMod p).val : ℤ)
  have hmod := Int.modEq_iff_dvd.mp (h b)
  have hpdZ : (p : ℤ) ∣ b ^ n - b := by
    have h1 : (p : ℤ) ∣ (((n - 1) * n : ℕ) : ℤ) := by exact_mod_cast hpd
    have h2 : (((n - 1) * n : ℕ) : ℤ) ∣ b ^ n - b := by
      obtain ⟨k, hk⟩ := hmod
      exact ⟨-k, by linarith⟩
    exact dvd_trans h1 h2
  have hz : ((b ^ n - b : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpdZ
  have hbg : (b : ZMod p) = (g : ZMod p) := by
    dsimp [b]
    exact_mod_cast ZMod.natCast_zmod_val (g : ZMod p)
  push_cast at hz
  rw [hbg] at hz
  have hgn : (g : ZMod p) ^ n = (g : ZMod p) := sub_eq_zero.mp hz
  have hg1 : g ^ (n - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hstep : (g : ZMod p) ^ (n - 1) * (g : ZMod p) = 1 * (g : ZMod p) := by
      have : n = (n - 1) + 1 := by omega
      rw [one_mul, ← pow_succ, ← this]
      exact hgn
    exact mul_right_cancel₀ (Units.ne_zero g) hstep
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hg1

private lemma next_prime_dvd {m d : ℕ} (hm : 0 < m) (hd : d ∣ m)
    (hsq : ∀ p, p.Prime → ¬ p * p ∣ m)
    (hpm : ∀ p, p.Prime → p ∣ m → p - 1 ∣ m)
    (hne : m ≠ d) :
    ∃ p, p.Prime ∧ p ∣ m / d ∧ ¬ p ∣ d ∧ p - 1 ∣ d := by
  set r := m / d
  have hdr : d * r = m := Nat.mul_div_cancel' hd
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdr
    omega
  have hr1 : r ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hdr
    exact hne hdr.symm
  let p := r.minFac
  have hp : p.Prime := Nat.minFac_prime hr1
  have hpr : p ∣ r := Nat.minFac_dvd r
  have hpm_dvd : p ∣ m := by
    rw [← hdr]
    exact dvd_mul_of_dvd_right hpr d
  have hnd : ¬ p ∣ d := by
    intro hpd
    exact hsq p hp (by rw [← hdr]; exact mul_dvd_mul hpd hpr)
  have hcop : Nat.Coprime (p - 1) r := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    let q := (Nat.gcd (p - 1) r).minFac
    have hq : q.Prime := Nat.minFac_prime hne1
    have hqg : q ∣ Nat.gcd (p - 1) r := Nat.minFac_dvd _
    have hqp1 : q ∣ p - 1 := dvd_trans hqg (Nat.gcd_dvd_left _ _)
    have hqr : q ∣ r := dvd_trans hqg (Nat.gcd_dvd_right _ _)
    have hq_le : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hqp1
    have hp_le : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqr
    have hp1 : 1 < p := hp.one_lt
    omega
  have hpred_d : p - 1 ∣ d := by
    have hpred_m : p - 1 ∣ d * r := by rw [hdr]; exact hpm p hp hpm_dvd
    exact hcop.dvd_of_dvd_mul_right hpred_m
  exact ⟨p, hp, hpr, hnd, hpred_d⟩

private lemma dvd_1806_list : ∀ d < 1807, d ∣ 1806 →
    d ∈ ([1, 2, 3, 6, 7, 14, 21, 42, 43, 86, 129, 258, 301, 602, 903, 1806] : List ℕ) := by
  decide +kernel

private lemma no_prime_after_1806 {p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ 1806)
    (hdvd : p - 1 ∣ 1806) : False := by
  have hle : p - 1 ≤ 1806 := Nat.le_of_dvd (by decide) hdvd
  have hmem := dvd_1806_list (p - 1) (by omega) hdvd
  have hp2 : 2 ≤ p := hp.two_le
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    have hpval : p = (p - 1) + 1 := by omega
    rw [h] at hpval
    rw [hpval] at hp hnd
  · exact hnd (by decide)
  · exact hnd (by decide)
  · exact absurd hp (by norm_num)
  · exact hnd (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact hnd (by decide)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)

theorem OMA.solution : OMA.R_oeis_a069051_R3.H2 := by
  intro n hn h
  set m := n - 1
  have hm_pos : 0 < m := by omega
  have hsq : ∀ p, p.Prime → ¬ p * p ∣ m := fun p hp hpp =>
    not_sq_dvd_of_modEq hn h hp (dvd_mul_of_dvd_left hpp n)
  have hpm : ∀ p, p.Prime → p ∣ m → p - 1 ∣ m := fun p hp hpd =>
    pred_dvd_of_modEq hn h hp (dvd_mul_of_dvd_left hpd n)
  by_cases hm1 : m = 1
  · left; omega
  have h2m : 2 ∣ m := by
    obtain ⟨p, hp, hpr, _, hp1⟩ := next_prime_dvd hm_pos (one_dvd m) hsq hpm hm1
    have : p = 2 := by
      have hle := Nat.le_of_dvd one_pos hp1
      have := hp.two_le
      omega
    subst this
    simpa using hpr
  by_cases hm2 : m = 2
  · right; left; omega
  have h6m : 6 ∣ m := by
    obtain ⟨p, hp, hpr, hnd, hp2⟩ := next_prime_dvd hm_pos h2m hsq hpm hm2
    have hle := Nat.le_of_dvd (by decide) hp2
    have hp3 : p = 3 := by
      have := hp.two_le
      have : p ≠ 2 := fun h2 => hnd (by rw [h2])
      omega
    subst hp3
    obtain ⟨k, hk⟩ := hpr
    have : 2 * (m / 2) = m := Nat.mul_div_cancel' h2m
    exact ⟨k, by linarith⟩
  by_cases hm6 : m = 6
  · right; right; left; omega
  have h42m : 42 ∣ m := by
    obtain ⟨p, hp, hpr, hnd, hp6⟩ := next_prime_dvd hm_pos h6m hsq hpm hm6
    have hle := Nat.le_of_dvd (by decide) hp6
    have hp7 : p = 7 := by
      have : ∀ q < 8, q.Prime → ¬ q ∣ 6 → q - 1 ∣ 6 → q = 7 := by decide
      exact this p (by omega) hp hnd hp6
    subst hp7
    obtain ⟨k, hk⟩ := hpr
    have : 6 * (m / 6) = m := Nat.mul_div_cancel' h6m
    exact ⟨k, by linarith⟩
  by_cases hm42 : m = 42
  · right; right; right; omega
  have h1806m : 1806 ∣ m := by
    obtain ⟨p, hp, hpr, hnd, hp42⟩ := next_prime_dvd hm_pos h42m hsq hpm hm42
    have hle := Nat.le_of_dvd (by decide) hp42
    have hp43 : p = 43 := by
      have : ∀ q < 44, q.Prime → ¬ q ∣ 42 → q - 1 ∣ 42 → q = 43 := by decide
      exact this p (by omega) hp hnd hp42
    subst hp43
    obtain ⟨k, hk⟩ := hpr
    have : 42 * (m / 42) = m := Nat.mul_div_cancel' h42m
    exact ⟨k, by linarith⟩
  by_cases hm1806 : m = 1806
  · exfalso
    have hn1807 : n = 1807 := by omega
    have h13 : 13 ∣ m * n := by
      rw [hm1806, hn1807]
      decide
    have h12 : 13 - 1 ∣ m := pred_dvd_of_modEq hn h (by decide) h13
    rw [hm1806] at h12
    omega
  · exfalso
    obtain ⟨p, hp, _, hnd, hp1806⟩ := next_prime_dvd hm_pos h1806m hsq hpm hm1806
    exact no_prime_after_1806 hp hnd hp1806
