import OMAReductions.R_mse_2749067_R1_H1_R1

open Finset

private def prodRange (M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, 0 => 1 % M
  | 0, a, _ => a % M
  | _ + 1, _, 0 => 1 % M
  | _ + 1, a, 1 => a % M
  | f + 1, a, len =>
    let half := len / 2
    (prodRange M f a half * prodRange M f (a + half) (len - half)) % M

private lemma prodRange_eq (M f : ℕ) :
    ∀ a len, len ≤ 2 ^ f → prodRange M f a len = (∏ i ∈ Finset.range len, (a + i)) % M := by
  induction f with
  | zero =>
    intro a len hlen
    have hle : len = 0 ∨ len = 1 := by omega
    rcases hle with rfl | rfl <;> simp [prodRange]
  | succ f ih =>
    intro a len hlen
    match len with
    | 0 => simp [prodRange]
    | 1 => simp [prodRange]
    | k + 2 =>
      simp only [prodRange]
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      have h1 : (k + 2) / 2 ≤ 2 ^ f := by omega
      have h2 : (k + 2) - (k + 2) / 2 ≤ 2 ^ f := by omega
      rw [ih a ((k + 2) / 2) h1, ih (a + (k + 2) / 2) ((k + 2) - (k + 2) / 2) h2]
      rw [← Nat.mul_mod]
      congr 1
      have hsplit : (k + 2) / 2 + ((k + 2) - (k + 2) / 2) = k + 2 := by omega
      conv_rhs => rw [← hsplit, Finset.prod_range_add]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      ring

private lemma fact_eq_prod_range (m : ℕ) :
    m.factorial = ∏ i ∈ Finset.range m, (1 + i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Finset.prod_range_succ, ← ih]
    ring

private lemma factMod_eq {m M : ℕ} (hm : m ≤ 2 ^ 11) :
    prodRange M 11 1 m = m.factorial % M := by
  rw [prodRange_eq M 11 1 m hm, fact_eq_prod_range]

private def noDivUpTo (p d : ℕ) : Bool :=
  match d with
  | 0 => true
  | 1 => true
  | k + 2 => (if k + 2 < p then p % (k + 2) != 0 else true) && noDivUpTo p (k + 1)

private lemma noDivUpTo_of_prime {p : ℕ} (hp : p.Prime) (d : ℕ) : noDivUpTo p d = true := by
  induction d with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [noDivUpTo, Bool.and_eq_true, ih, and_true]
      split_ifs with hlt
      · simp only [bne_iff_ne, ne_eq]
        intro hmod
        have hdvd : j + 2 ∣ p := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd (j + 2) hdvd with h1 | hself <;> omega
      · rfl

private def isCand (m : ℕ) : Bool :=
  m != 562 && noDivUpTo (m + 1) 45

private def checkOne (m : ℕ) : Bool :=
  if isCand m then (prodRange ((m + 1) ^ 2) 11 1 m + 1) % ((m + 1) ^ 2) != 0 else true

private def checkBin (P : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, 0 => true
  | 0, a, _ => P a
  | _ + 1, _, 0 => true
  | _ + 1, a, 1 => P a
  | f + 1, a, len =>
    let half := len / 2
    checkBin P f a half && checkBin P f (a + half) (len - half)

private lemma checkBin_sound (P : ℕ → Bool) (f : ℕ) :
    ∀ a len, len ≤ 2 ^ f → checkBin P f a len = true → ∀ m, a ≤ m → m < a + len → P m = true := by
  induction f with
  | zero =>
    intro a len hlen hchk m hlo hhi
    have hle : len = 0 ∨ len = 1 := by omega
    rcases hle with rfl | rfl
    · omega
    · have : m = a := by omega
      subst this
      exact hchk
  | succ f ih =>
    intro a len hlen hchk m hlo hhi
    match len with
    | 0 => omega
    | 1 =>
      have : m = a := by omega
      subst this
      exact hchk
    | k + 2 =>
      simp only [checkBin, Bool.and_eq_true] at hchk
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      have h1 : (k + 2) / 2 ≤ 2 ^ f := by omega
      have h2 : (k + 2) - (k + 2) / 2 ≤ 2 ^ f := by omega
      by_cases hm : m < a + (k + 2) / 2
      · exact ih a ((k + 2) / 2) h1 hchk.1 m hlo hm
      · exact ih (a + (k + 2) / 2) ((k + 2) - (k + 2) / 2) h2 hchk.2 m (by omega) (by omega)

private lemma cr_all : checkBin checkOne 11 20 1981 = true := by decide +kernel

private lemma check_562_val : (prodRange 569 11 1 562 + 1) % 569 = 261 := by decide +kernel

private lemma noSq261_569 : checkBin (fun r => (r * r) % 569 != 261) 10 0 569 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_2749067_R1_H1_R1.H1 := by
  intro m x h20 h2000 hdvd heq
  have hp : (m + 1).Prime := by
    by_contra hnp
    have hne1 : m + 1 ≠ 1 := by omega
    have hmin_p : (m + 1).minFac.Prime := Nat.minFac_prime hne1
    have hmin_dvd : (m + 1).minFac ∣ m + 1 := Nat.minFac_dvd (m + 1)
    have hmin_le : (m + 1).minFac ≤ m := by
      have hle : (m + 1).minFac ≤ m + 1 := Nat.minFac_le (by omega)
      have hne : (m + 1).minFac ≠ m + 1 := by
        intro hEq
        exact hnp (hEq ▸ hmin_p)
      omega
    have hdvd_fact : (m + 1).minFac ∣ m.factorial :=
      Nat.dvd_factorial hmin_p.pos hmin_le
    have hdvd_sq : m + 1 ∣ (m + 1) ^ 2 := dvd_pow_self (m + 1) (by decide : 2 ≠ 0)
    have hdvd_succ : (m + 1).minFac ∣ m.factorial + 1 :=
      dvd_trans hmin_dvd (dvd_trans hdvd_sq hdvd)
    have hdvd_one : (m + 1).minFac ∣ 1 :=
      (Nat.dvd_add_right hdvd_fact).mp hdvd_succ
    exact hmin_p.not_dvd_one hdvd_one
  by_cases hm562 : m = 562
  · subst hm562
    have hsq : Nat.factorial 562 + 1 = (10 * x + 1) * (10 * x + 1) := by
      rw [heq]; ring
    have hmod1 : (Nat.factorial 562 + 1) % 569 = 261 := by
      rw [← Nat.mod_add_mod, ← factMod_eq (by decide : 562 ≤ 2 ^ 11)]
      exact check_562_val
    have hmod2 : ((10 * x + 1) % 569 * ((10 * x + 1) % 569)) % 569 = 261 := by
      rw [← Nat.mul_mod, ← hsq, hmod1]
    have hne := checkBin_sound (fun r => (r * r) % 569 != 261) 10 0 569
      (by decide : 569 ≤ 2 ^ 10) noSq261_569 ((10 * x + 1) % 569) (Nat.zero_le _)
      (Nat.mod_lt _ (by decide : 0 < 569))
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne hmod2
  · have hchk : checkOne m = true :=
      checkBin_sound checkOne 11 20 1981 (by decide) cr_all m h20 (by omega)
    have hcand : isCand m = true := by
      simp [isCand, hm562, noDivUpTo_of_prime hp]
    simp only [checkOne, hcand, ↓reduceIte, bne_iff_ne, ne_eq] at hchk
    have hzero : (prodRange ((m + 1) ^ 2) 11 1 m + 1) % ((m + 1) ^ 2) = 0 := by
      rw [factMod_eq (by omega : m ≤ 2 ^ 11), Nat.mod_add_mod]
      exact Nat.mod_eq_zero_of_dvd hdvd
    exact hchk hzero
