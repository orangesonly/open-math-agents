import OMAReductions.R_oeis_a099118_R2_H1_R1

-- Step oeis-a099118.R2.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a099118_R2_H1_R1.H2 := by
  intro n P Q M hn hM hP hQ hdiv
  have hcop : Nat.Coprime n (n + 1) := by simp
  have hPQ : P * Q ∣ n * (n + 1) := by
    have hPc : Nat.Coprime P Q := Nat.Coprime.coprime_dvd_left hP (Nat.Coprime.coprime_dvd_right hQ hcop)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hPc (dvd_mul_of_dvd_left hP _) (dvd_mul_of_dvd_right hQ _)
  have hPQn : P * Q ∣ M := dvd_trans hPQ hdiv
  let z := n * (n + 1) / (P * Q)
  have hzpos : 0 < P * Q := by
    have : 0 < P := Nat.pos_of_dvd_of_pos hP hn
    have : 0 < Q := Nat.pos_of_dvd_of_pos hQ (by omega)
    positivity
  have hzmul : P * Q * z = n * (n + 1) := Nat.mul_div_cancel' hPQ
  have hzdiv : z ∣ M / (P * Q) := by
    have hMeq : M = (P * Q) * (M / (P * Q)) := (Nat.mul_div_cancel' hPQn).symm
    have : P * Q * z ∣ P * Q * (M / (P * Q)) := by
      rw [hzmul, ← hMeq]
      exact hdiv
    exact (Nat.mul_dvd_mul_iff_left hzpos).1 this
  have hzmem : z ∈ (M / (P * Q)).divisors := by
    apply Nat.mem_divisors.mpr
    refine ⟨hzdiv, ?_⟩
    exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hM hPQn) hzpos)
  refine ⟨z, hzmem, ?_⟩
  dsimp
  have hD : 4 * (P * Q) * z + 1 = (2 * n + 1) ^ 2 := by
    have : 4 * (P * Q) * z = 4 * (n * (n + 1)) := by
      rw [← hzmul]
      ring
    rw [this]
    ring
  have hsqrt : Nat.sqrt (4 * (P * Q) * z + 1) = 2 * n + 1 := by
    rw [hD, Nat.sqrt_eq']
  rw [hsqrt]
  refine ⟨by rw [hD], ?_, ?_⟩
  · have : 2 * n + 1 - 1 = 2 * n := by omega
    rw [this]
    exact Nat.mul_dvd_mul_left 2 hP
  · have : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
    rw [this]
    exact Nat.mul_dvd_mul_left 2 hQ
