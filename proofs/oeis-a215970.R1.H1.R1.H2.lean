import OMAReductions.R_oeis_a215970_R1_H1_R1

-- Step oeis-a215970.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a215970_R1_H1_R1.H2 := by
  intro f C hC hf
  let g : ℕ → ℝ := fun n => if n.Prime then f n else 0
  have hbase : Summable (fun n : ℕ => C * (1 / (n : ℝ) ^ 2)) := by
    have hs : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv).mpr (by norm_num)
    simpa only [one_div] using hs.mul_left C
  have hg : Summable g := by
    apply Summable.of_norm_bounded hbase
    intro n
    rw [Real.norm_eq_abs]
    by_cases hn : n.Prime
    · have e : g n = f n := by simp [g, hn]
      rw [e]
      calc
        |f n| ≤ C / (n : ℝ) ^ 2 := hf n hn
        _ = C * (1 / (n : ℝ) ^ 2) := by ring
    · have e : g n = 0 := by simp [g, hn]
      rw [e, abs_zero]
      exact mul_nonneg hC (by positivity)
  have hlim := hg.hasSum.tendsto_sum_nat
  have heq : (fun N : ℕ => ∑ p ∈ Nat.primesBelow N, f p) =
      (fun N : ℕ => ∑ p ∈ Finset.range N, g p) := by
    funext N
    rw [Nat.primesBelow_eq_filter_range, Finset.sum_filter]
  rw [heq]
  exact hlim
