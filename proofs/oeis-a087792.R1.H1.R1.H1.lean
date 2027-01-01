import OMAReductions.R_oeis_a087792_R1_H1_R1

-- Step oeis-a087792.R1.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open OMA.S_oeis_a087792

private lemma ceil_thirds (m : ℕ) :
    ⌈((m : ℚ) / 3)⌉ = (((m + 2) / 3 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff]
  simp only [Int.cast_natCast]
  constructor
  · have h : 3 * ((m + 2) / 3) < m + 3 := by omega
    have hR : 3 * (((m + 2) / 3 : ℕ) : ℚ) < (m : ℚ) + 3 := by exact_mod_cast h
    linarith
  · have h : m ≤ 3 * ((m + 2) / 3) := by omega
    have hR : (m : ℚ) ≤ 3 * (((m + 2) / 3 : ℕ) : ℚ) := by exact_mod_cast h
    linarith

private lemma orbit (k : ℕ) :
    S^[k + 1] 1 =
      4 * (((fun a : ℕ => (4 * a + 2) / 3)^[k] 1 : ℕ) : ℚ) / 3 := by
  induction k with
  | zero =>
    simp [S]
  | succ k ih =>
    rw [Function.iterate_succ_apply' S (k + 1), ih,
        Function.iterate_succ_apply' (fun a : ℕ => (4 * a + 2) / 3)]
    unfold S
    have hc := ceil_thirds (4 * ((fun a : ℕ => (4 * a + 2) / 3)^[k] 1))
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hc
    rw [hc, Int.cast_natCast]
    ring

theorem OMA.solution : OMA.R_oeis_a087792_R1_H1_R1.H1 := by
  intro k
  unfold P
  rw [orbit]
  generalize (fun a : ℕ => (4 * a + 2) / 3)^[k] 1 = b
  have heq : 4 * (b : ℚ) / 3 = ((4 * b : ℕ) : ℚ) / ((3 : ℕ) : ℚ) := by
    push_cast
    rfl
  rw [heq, Rat.den_div_natCast_eq_one_iff _ _ (by decide)]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod]
  omega
