import OMAReductions.R_OeisA237348_conjecture_2_R2_H1_R1

-- Step OeisA237348.conjecture_2.R2.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

private lemma linear_le_pow : ∀ k : ℕ, 5 ≤ k → 4 * (k + 1) ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc
      4 * (k + 1 + 1) ≤ 4 * (k + 1) + 4 * (k + 1) := by omega
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_two]

theorem OMA.solution : OMA.R_OeisA237348_conjecture_2_R2_H1_R1.H1 := by
  intro k
  by_cases hk : k ≤ 4
  · interval_cases k <;> decide +kernel
  · have hk5 : 5 ≤ k := by omega
    let x : ℕ := (k + 1) * 2 ^ k
    have hxpos : 0 < x := by dsimp [x]; positivity
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2x : (2 : ℝ) ^ k ≤ (x : ℝ) := by
      dsimp [x]
      push_cast
      nlinarith [show (0 : ℝ) ≤ k by positivity]
    have hx1 : (1 : ℝ) < (x : ℝ) := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hc := Chebyshev.pi_le_log4_mul_div hx1
    rw [Nat.floor_natCast] at hc
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hlogs : (k : ℝ) / 2 * Real.log 2 ≤ Real.log (Real.sqrt (x : ℝ)) := by
      have h1 := Real.log_le_log hpowpos h2x
      rw [Real.log_pow] at h1
      rw [Real.log_sqrt (by positivity)]
      linarith
    have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk5
    have hden : 0 < (k : ℝ) / 2 * Real.log 2 := by positivity
    have hfrac : Real.log 4 * (x : ℝ) / Real.log (Real.sqrt (x : ℝ)) ≤
        5 * (2 : ℝ) ^ k := by
      calc
        Real.log 4 * (x : ℝ) / Real.log (Real.sqrt (x : ℝ))
            ≤ Real.log 4 * (x : ℝ) / ((k : ℝ) / 2 * Real.log 2) := by
              apply div_le_div_of_nonneg_left
              · have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
                positivity
              · exact hden
              · exact hlogs
        _ = (4 * ((k : ℝ) + 1) / (k : ℝ)) * (2 : ℝ) ^ k := by
              rw [hlog4]
              dsimp [x]
              push_cast
              field_simp
              ring
        _ ≤ 5 * (2 : ℝ) ^ k := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [div_le_iff₀ (by positivity)]
              linarith
    have hkp : 4 * (k + 1) ≤ 2 ^ k := linear_le_pow k hk5
    have hs : Real.sqrt (x : ℝ) ≤ (2 : ℝ) ^ k / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      have hkpR : 4 * ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast hkp
      dsimp [x]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hkpR (show (0 : ℝ) ≤ (2 : ℝ)^k by positivity)]
    have hfinal : (Nat.primeCounting x : ℝ) ≤ 6 * (2 : ℝ) ^ k := by
      linarith
    exact_mod_cast hfinal
