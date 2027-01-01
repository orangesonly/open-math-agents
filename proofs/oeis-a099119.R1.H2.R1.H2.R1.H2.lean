import OMAReductions.R_oeis_a099119_R1_H2_R1_H2_R1

-- Step oeis-a099119.R1.H2.R1.H2.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a099119_R1_H2_R1_H2_R1.H2 := by
  intro X Y P Q d B z C hX hY hP hQ hB hdiff hC
  dsimp
  let L := max (B + 1) (max P Q)
  have hP_le : P ≤ X := Nat.le_of_dvd hX hP
  have hQ_le : Q ≤ Y := Nat.le_of_dvd hY hQ
  have hB1 : B + 1 ≤ max X Y := by omega
  have hPQ : max P Q ≤ max X Y := max_le_max hP_le hQ_le
  have hL : L ≤ max X Y := max_le hB1 hPQ
  have hprod : L * (L - d) ≤ X * Y := by
    rcases hdiff with h | h
    · -- X = Y + d, so max = X = Y + d
      have hmax : max X Y = X := by omega
      have hLY : L ≤ Y + d := by omega
      by_cases hd : d ≤ L
      · have h1 : L - d ≤ Y := by omega
        have hmul := Nat.mul_le_mul hLY h1
        -- L * (L - d) ≤ (Y + d) * Y = X * Y
        have : (Y + d) * Y = X * Y := by rw [h, mul_comm]
        exact hmul.trans_eq this
      · have : L - d = 0 := by omega
        simp [this]
    · have hmax : max X Y = Y := by omega
      have hLX : L ≤ X + d := by omega
      by_cases hd : d ≤ L
      · have h1 : L - d ≤ X := by omega
        have hmul := Nat.mul_le_mul hLX h1
        have : (X + d) * X = X * Y := by rw [h, mul_comm]
        exact hmul.trans_eq this
      · have : L - d = 0 := by omega
        simp [this]
  have := Nat.mul_le_mul_right z hprod
  -- L * (L - d) * z ≤ X * Y * z = C
  rw [hC] at this
  simpa [L, mul_assoc] using this
