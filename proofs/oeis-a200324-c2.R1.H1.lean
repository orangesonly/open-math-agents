import OMAReductions.R_oeis_a200324_c2_R1

-- Step oeis-a200324-c2.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open Finset

theorem OMA.solution : OMA.R_oeis_a200324_c2_R1.H1 := by
  intro m p hlo hhi hcard
  by_contra hn
  have hno : ∀ q : ℕ, p < q → q ≤ p + 2 * m → ¬ Nat.Prime q := by
    intro q hq1 hq2 hq
    exact hn ⟨q, hq1, hq2, hq⟩
  have hsub : Icc p (p + m) ⊆
      (Icc ((5 * m) ^ 2) ((5 * (m + 1)) ^ 2 + m)).filter
        (fun t => ∀ k ∈ Ioc t (t + m), ¬ Nat.Prime k) := by
    intro t ht
    rw [mem_Icc] at ht
    apply mem_filter.mpr
    constructor
    · rw [mem_Icc]
      omega
    · intro k hk
      rw [mem_Ioc] at hk
      exact hno k (by omega) (by omega)
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  omega
