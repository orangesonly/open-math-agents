import OMAReductions.R_oeis_a087792_R1_H1_R1

-- Step oeis-a087792.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a087792_R1_H1_R1.H2 := by
  intro f hf C hC h N
  by_cases hN : N = 0
  · subst N
    simpa using h 0
  let t := Nat.sqrt N
  have ht1 : 1 ≤ t := by
    have : 1 ≤ N := by omega
    exact Nat.le_sqrt'.mpr (by simpa using this)
  have hlo : t ^ 2 ≤ N := Nat.sqrt_le' N
  have hhi : N < (t + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hflo : (f (t ^ 2) : ℝ) ≤ (f N : ℝ) := by exact_mod_cast hf hlo
  have hfhi : (f N : ℝ) ≤ (f ((t + 1) ^ 2) : ℝ) := by
    exact_mod_cast hf (show N ≤ (t + 1) ^ 2 by omega)
  have h1 := abs_le.mp (h t)
  have h2 := abs_le.mp (h (t + 1))
  have hlR : (t : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hlo
  have hhR : (N : ℝ) ≤ ((t : ℝ) + 1) ^ 2 := by
    exact_mod_cast (show N ≤ (t + 1) ^ 2 by omega)
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hts : (t : ℝ) ≤ Real.sqrt N := by
    have := Real.sqrt_le_sqrt hlR
    rwa [Real.sqrt_sq (by positivity)] at this
  push_cast at h2
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg hC (sub_nonneg.mpr hts), mul_nonneg hC (show (0 : ℝ) ≤ t by positivity)]
  · nlinarith [mul_nonneg hC (sub_nonneg.mpr hts), mul_nonneg hC (show (0 : ℝ) ≤ (t : ℝ) - 1 by linarith)]
