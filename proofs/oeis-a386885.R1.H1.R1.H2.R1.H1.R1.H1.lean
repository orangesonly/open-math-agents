import OMAReductions.R_oeis_a386885_R1_H1_R1_H2_R1_H1_R1

-- Step oeis-a386885.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open OMA.S_oeis_a386885

theorem OMA.solution : OMA.R_oeis_a386885_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro a y hy
  unfold step
  by_cases he : y % 2 = 0
  · rw [if_pos he, if_pos he]
    have habs : (y / 2).natAbs * 2 = y.natAbs := by
      have := Int.natAbs_mul (y / 2) 2
      have hmul : y / 2 * 2 = y := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero he)
      rw [hmul] at this
      simpa using this.symm
    have hle : 2 * a * (y / 2).natAbs ≤ a * y.natAbs := by
      have : 2 * (y / 2).natAbs = y.natAbs := by
        rw [mul_comm]
        exact habs
      nlinarith
    simpa [Int.natAbs_neg] using hle
  · rw [if_neg he, if_neg he]
    have hodd : |3 * y + 1| ≤ 3 * |y| + 1 := by
      calc
        |3 * y + 1| ≤ |3 * y| + |(1 : ℤ)| := abs_add_le _ _
        _ = 3 * |y| + 1 := by simp
    have hyabs : (a : ℤ) ≤ |y| := by
      simpa [Int.natCast_natAbs] using (Int.ofNat_le.mpr hy)
    by_cases ha : a = 0
    · subst ha
      simp
    · have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast Nat.pos_of_ne_zero ha
      have hbound : (a : ℤ) * |3 * y + 1| ≤ (3 * a + 1) * |y| := by
        have h1 : (a : ℤ) * |3 * y + 1| ≤ a * (3 * |y| + 1) :=
          mul_le_mul_of_nonneg_left hodd (by positivity)
        have h2 : (a : ℤ) * (3 * |y| + 1) ≤ (3 * a + 1) * |y| := by
          nlinarith
        exact h1.trans h2
      have hnat : a * (3 * y + 1).natAbs ≤ (3 * a + 1) * y.natAbs := by
        have := hbound
        have e1 : |3 * y + 1| = ((3 * y + 1).natAbs : ℤ) := (Int.natCast_natAbs _).symm
        have e2 : |y| = (y.natAbs : ℤ) := (Int.natCast_natAbs _).symm
        rw [e1, e2] at this
        exact_mod_cast this
      nlinarith
