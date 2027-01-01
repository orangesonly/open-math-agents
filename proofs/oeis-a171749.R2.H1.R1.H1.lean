import OMAReductions.R_oeis_a171749_R2_H1_R1

-- Step oeis-a171749.R2.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a171749_R2_H1_R1.H1 := by
  intro d hd f w hper hzero hf hmono hw n
  let F : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, f i
  have hshift : ∀ k, F (k + d) = F k := by
    intro k
    dsimp [F]
    rw [add_comm k d, Finset.sum_range_add]
    have : ∀ j, f (d + j) = f j := by
      intro j
      rw [add_comm d j]
      exact hper j
    simp_rw [this]
    rw [hzero, zero_add]
  have hmod : ∀ k, F k = F (k % d) := by
    intro k
    have hmul : ∀ q r, F (d * q + r) = F r := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ]
        have : d * q + d + r = (d * q + r) + d := by omega
        rw [this, hshift, ih]
    have := Nat.div_add_mod k d
    conv_lhs => rw [← this]
    exact hmul _ _
  have hF : ∀ k, |F k| ≤ (d : ℝ) := by
    intro k
    rw [hmod k]
    calc
      |F (k % d)| ≤ ∑ i ∈ Finset.range (k % d), |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (k % d), (1 : ℝ) := Finset.sum_le_sum (fun i _ => hf i)
      _ = ((k % d : ℕ) : ℝ) := by simp
      _ ≤ (d : ℝ) := by exact_mod_cast (Nat.mod_lt k hd).le
  let S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, f i * w i
  have hT : ∀ k, |S k - F k * w k| ≤ (d : ℝ) * (w k - w 0) := by
    intro k
    induction k with
    | zero => simp [S, F]
    | succ k ih =>
      have hFs : F (k + 1) = F k + f k := by simp [F, Finset.sum_range_succ]
      have hSs : S (k + 1) = S k + f k * w k := by simp [S, Finset.sum_range_succ]
      have he : S (k + 1) - F (k + 1) * w (k + 1) =
          (S k - F k * w k) + F (k + 1) * (w k - w (k + 1)) := by
        rw [hFs, hSs]
        ring
      have hdiff : 0 ≤ w (k + 1) - w k := sub_nonneg.mpr (hmono (Nat.le_succ k))
      have hb : |F (k + 1) * (w k - w (k + 1))| ≤ (d : ℝ) * (w (k + 1) - w k) := by
        rw [abs_mul, abs_sub_comm (w k)]
        rw [abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_right (hF _) hdiff
      rw [he]
      calc
        _ ≤ |S k - F k * w k| + |F (k + 1) * (w k - w (k + 1))| := abs_add_le _ _
        _ ≤ (d : ℝ) * (w k - w 0) + (d : ℝ) * (w (k + 1) - w k) := add_le_add ih hb
        _ = _ := by ring
  have h1 := hT n
  have h2 : |F n * w n| ≤ (d : ℝ) * w n := by
    rw [abs_mul, abs_of_nonneg (hw n)]
    exact mul_le_mul_of_nonneg_right (hF n) (hw n)
  have h3 : |S n| ≤ |S n - F n * w n| + |F n * w n| := by
    calc
      |S n| = |(S n - F n * w n) + F n * w n| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h4 : 0 ≤ (d : ℝ) * w 0 := mul_nonneg (Nat.cast_nonneg _) (hw 0)
  change |S n| ≤ _
  nlinarith
