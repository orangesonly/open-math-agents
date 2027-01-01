import OMAReductions.R_oeis_a007497_R1_H3_R2_H2_R1_H2_R1

-- Step oeis-a007497.R1.H3.R2.H2.R1.H2.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open OMA.S_oeis_a007497 ArithmeticFunction

private lemma a_pos : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      have : a (n + 2) = sigma 1 (a (n + 1)) := rfl
      rw [this]
      have hp : 0 < a (n + 1) := ih (by omega)
      exact sigma_pos 1 (a (n + 1)) hp.ne'

private lemma a_succ {n : ℕ} (hn : 1 ≤ n) : a (n + 1) = sigma 1 (a n) := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem OMA.solution : OMA.R_oeis_a007497_R1_H3_R2_H2_R1_H2_R1.H2 := by
  intro n hn
  have hpos := a_pos n hn
  have hnext : a (n + 1) = sigma 1 (a n) := a_succ hn
  have hprod : a (n + 1) =
      ∏ r ∈ (a n).primeFactors, ∑ j ∈ Finset.range ((a n).factorization r + 1), r ^ j := by
    rw [hnext, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hpos.ne']
    simp
  have hne : ∀ r ∈ (a n).primeFactors,
      (∑ j ∈ Finset.range ((a n).factorization r + 1), r ^ j) ≠ 0 := by
    intro r hr
    have hs : 0 < ∑ j ∈ Finset.range ((a n).factorization r + 1), r ^ j := by
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ?_
      refine ⟨0, by simp, ?_⟩
      simp
    exact hs.ne'
  refine ⟨?_, ?_⟩
  · rw [hnext]
    exact sigma_pos 1 (a n) hpos.ne'
  · intro q
    rw [hprod, Nat.factorization_prod hne]
    simp [Finsupp.finset_sum_apply]
