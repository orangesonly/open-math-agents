import OMAReductions.R_oeis_a305317_R1_H1_R1_H2_R1

-- Step oeis-a305317.R1.H1.R1.H2.R1.H3
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a305317_R1_H1_R1_H2_R1.H3 := by
  intro t m a u p q hpq hsum h4 hcop ha hu
  have hm : 0 < m := by omega
  have hau : a < u := by
    by_contra hn
    have : u ≤ a := by omega
    have hsq : u ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left this 2
    have : m * p < m * q := Nat.mul_lt_mul_of_pos_left hpq hm
    omega
  let D := u - a
  have hD : 0 < D := by dsimp [D]; omega
  have hDa : a + D = u := by dsimp [D]; omega
  have hDlt : D < m := by omega
  have hprod : D * (a + u) = m * (q - p) := by
    have hz : ((u - a : ℕ) : ℤ) * ((a : ℤ) + u) =
        (m : ℤ) * ((q - p : ℕ) : ℤ) := by
      rw [Nat.cast_sub hau.le, Nat.cast_sub hpq.le]
      have ha' : (a : ℤ) ^ 2 + (t : ℤ) ^ 2 = (m : ℤ) * p := by exact_mod_cast ha
      have hu' : (u : ℤ) ^ 2 + (t : ℤ) ^ 2 = (m : ℤ) * q := by exact_mod_cast hu
      linear_combination hu' - ha'
    exact_mod_cast hz
  let k := Nat.gcd m D
  have hk : 0 < k := Nat.gcd_pos_of_pos_left D hm
  have hkm : k ∣ m := Nat.gcd_dvd_left m D
  have hkD : k ∣ D := Nat.gcd_dvd_right m D
  obtain ⟨w, hw⟩ := hkm
  obtain ⟨i, hi⟩ := hkD
  have hwpos : 0 < w := by
    by_contra hn
    have : w = 0 := by omega
    simp [this] at hw
    omega
  have hipos : 0 < i := by
    by_contra hn
    have : i = 0 := by omega
    simp [this] at hi
    omega
  have hwi : i * (a + u) = w * (q - p) := by
    apply Nat.eq_of_mul_eq_mul_left hk
    calc
      k * (i * (a + u)) = D * (a + u) := by rw [hi]; ring
      _ = m * (q - p) := hprod
      _ = k * (w * (q - p)) := by rw [hw]; ring
  have hcopwi : Nat.Coprime w i := by
    have hg : Nat.gcd (k * w) (k * i) = k := by
      rw [← hw, ← hi]
    rw [Nat.gcd_mul_left] at hg
    exact Nat.eq_of_mul_eq_mul_left hk (by simpa using hg)
  have hwdvd : w ∣ a + u := by
    apply hcopwi.dvd_of_dvd_mul_left
    exact ⟨q - p, hwi⟩
  obtain ⟨j, hj⟩ := hwdvd
  have hjpos : 0 < j := by
    by_contra hn
    have : j = 0 := by omega
    simp [this] at hj
    omega

  -- k and w cannot share a prime divisor.
  have hcopkw : Nat.Coprime k w := by
    by_contra hnc
    let r := (Nat.gcd k w).minFac
    have hr : Nat.Prime r := Nat.minFac_prime hnc
    have hrk : r ∣ k := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left k w)
    have hrw : r ∣ w := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right k w)
    have hrD : r ∣ D := hrk.trans ⟨i, hi⟩
    have hrs : r ∣ a + u := hrw.trans ⟨j, hj⟩
    have hr2a : r ∣ 2 * a := by
      have := Nat.dvd_sub hrs hrD
      have heq : a + u - D = 2 * a := by omega
      rwa [heq] at this
    rcases (hr.dvd_mul).mp hr2a with hr2 | hra
    · have hr_eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
      rw [hr_eq] at hrk hrw
      apply h4
      rw [hw]
      exact Nat.mul_dvd_mul hrk hrw
    · have hrm : r ∣ m := hrk.trans ⟨w, hw⟩
      have : r ∣ Nat.gcd m a := Nat.dvd_gcd hrm hra
      rw [hcop.gcd_eq_one] at this
      exact hr.not_dvd_one this

  have parity1 : 2 ∣ D → 2 ∣ a + u := by
    intro h
    omega
  have parity2 : 2 ∣ a + u → 2 ∣ D := by
    intro h
    omega

  have hk2 : 2 < k := by
    by_contra hn
    have hkcases : k = 1 ∨ k = 2 := by omega
    rcases hkcases with hk1 | hk1
    · have hmw : m = w := by simpa [hk1] using hw
      have : w ≤ a + u := by
        rw [hj]
        exact Nat.le_mul_of_pos_right w hjpos
      omega
    · have hj1 : j = 1 := by
        by_contra hne
        have hj2 : 2 ≤ j := by omega
        have : w * 2 ≤ w * j := Nat.mul_le_mul_left w hj2
        rw [hk1] at hw
        omega
      have hs : a + u = w := by simpa [hj1] using hj
      have h2D : 2 ∣ D := ⟨i, by simpa [hk1] using hi⟩
      have h2w : 2 ∣ w := by rw [← hs]; exact parity1 h2D
      apply h4
      rw [hw, hk1]
      exact Nat.mul_dvd_mul (dvd_refl 2) h2w

  have hw2 : 2 < w := by
    by_contra hn
    have hwcases : w = 1 ∨ w = 2 := by omega
    rcases hwcases with hw1 | hw1
    · have hmk : m = k := by simpa [hw1] using hw
      have : k ≤ D := by
        rw [hi]
        exact Nat.le_mul_of_pos_right k hipos
      omega
    · have hi1 : i = 1 := by
        by_contra hne
        have hi2 : 2 ≤ i := by omega
        have : k * 2 ≤ k * i := Nat.mul_le_mul_left k hi2
        rw [hw1] at hw
        omega
      have hDk : D = k := by simpa [hi1] using hi
      have h2s : 2 ∣ a + u := ⟨j, by simpa [hw1] using hj⟩
      have h2k : 2 ∣ k := by rw [← hDk]; exact parity2 h2s
      apply h4
      rw [hw, hw1]
      exact Nat.mul_dvd_mul h2k (dvd_refl 2)

  have hq : q = p + i * j := by
    have : m * (q - p) = m * (i * j) := by
      rw [← hprod, hi, hj, hw]
      ring
    have := Nat.eq_of_mul_eq_mul_left hm this
    omega
  refine ⟨k, w, i, j, hk2, hw2, hcopkw, hw, hipos, hjpos, ?_, hj, hq⟩
  rw [← hi]
  exact hDa
