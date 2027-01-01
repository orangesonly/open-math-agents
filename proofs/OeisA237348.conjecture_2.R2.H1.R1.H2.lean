import OMAReductions.R_OeisA237348_conjecture_2_R2_H1_R1

-- Step OeisA237348.conjecture_2.R2.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open Finset

theorem OMA.solution : OMA.R_OeisA237348_conjecture_2_R2_H1_R1.H2 := by
  intro c x n hn
  apply Finset.card_le_card_of_injOn (fun p => Nat.count Nat.Prime p + 1)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_primesLE] at hp
    obtain ⟨⟨hpx, hpprime⟩, hpc⟩ := hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
        exact (Nat.count_succ_eq_succ_count_iff).mpr hpprime
      have h2 : Nat.count Nat.Prime (p + 1) ≤ Nat.count Nat.Prime (x + 1) :=
        Nat.count_monotone _ (by omega)
      change Nat.count Nat.Prime (x + 1) < n at hn
      omega
    · simpa [Nat.nth_count hpprime] using hpc
  · intro p hp q hq heq
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_primesLE] at hp hq
    have hc : Nat.count Nat.Prime p = Nat.count Nat.Prime q := by
      dsimp at heq
      omega
    have hp' := Nat.nth_count hp.1.2
    have hq' := Nat.nth_count hq.1.2
    rw [hc] at hp'
    exact hp'.symm.trans hq'
