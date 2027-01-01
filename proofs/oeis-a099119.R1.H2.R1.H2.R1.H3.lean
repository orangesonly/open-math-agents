import OMAReductions.R_oeis_a099119_R1_H2_R1_H2_R1

-- Step oeis-a099119.R1.H2.R1.H2.R1.H3
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a099119_R1_H2_R1_H2_R1.H3 := by
  intro X Y P Q d B g F z hz hP hQ hB hdiff hprod hgcd
  dsimp
  have hdiv : g * F / z = X * Y := by
    rw [← hprod]
    exact Nat.mul_div_cancel _ hz
  have hD : d ^ 2 + 4 * (g * F / z) = (X + Y) ^ 2 := by
    rw [hdiv]
    rcases hdiff with h | h
    · subst h
      ring
    · subst h
      ring
  have hW : Nat.sqrt (d ^ 2 + 4 * (g * F / z)) = X + Y := by
    rw [hD, Nat.sqrt_eq']
  rw [hW]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hD]
  · -- 2 * B < X + Y + d = 2 * max X Y
    rcases hdiff with h | h
    · have : X + Y + d = 2 * X := by omega
      rw [this]
      have : max X Y = X := by omega
      omega
    · have : X + Y + d = 2 * Y := by omega
      rw [this]
      have : max X Y = Y := by omega
      omega
  · rcases hdiff with h | h
    · have h1 : (X + Y + d) / 2 = X := by omega
      have h2 : (X + Y - d) / 2 = Y := by omega
      rw [h1, h2, hgcd]
    · have h1 : (X + Y + d) / 2 = Y := by omega
      have h2 : (X + Y - d) / 2 = X := by omega
      rw [h1, h2, Nat.gcd_comm, hgcd]
  · rcases hdiff with h | h
    · left
      constructor
      · have : X + Y + d = 2 * X := by omega
        rw [this]
        exact Nat.mul_dvd_mul_left 2 hP
      · have : X + Y - d = 2 * Y := by omega
        rw [this]
        exact Nat.mul_dvd_mul_left 2 hQ
    · right
      constructor
      · have : X + Y - d = 2 * X := by omega
        rw [this]
        exact Nat.mul_dvd_mul_left 2 hP
      · have : X + Y + d = 2 * Y := by omega
        rw [this]
        exact Nat.mul_dvd_mul_left 2 hQ
