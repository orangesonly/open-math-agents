import OMAReductions.R_oeis_a386885_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a386885.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a386885_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro x hx
  dsimp
  let f := fun y : ℤ => -((if y % 2 = 0 then y else 3 * y + 1) / 2)
  have hneg_pos : ∀ y : ℤ, y < 0 → 0 < f y := by
    intro y hy
    dsimp [f]
    by_cases he : y % 2 = 0
    · simp [he]
      omega
    · simp [he]
      omega
  have hpos_neg : ∀ y : ℤ, 0 < y → f y < 0 := by
    intro y hy
    dsimp [f]
    by_cases he : y % 2 = 0
    · simp [he]
      omega
    · simp [he]
      omega
  have hall : ∀ i : ℕ, (f^[i] x < 0 ↔ i % 2 = 0) ∧ f^[i] x ≠ 0 := by
    intro i
    induction i with
    | zero =>
      constructor
      · simp [hx]
      · intro h; exact (ne_of_lt hx) h
    | succ i ih =>
      have hstep : f^[i + 1] x = f (f^[i] x) := Function.iterate_succ_apply' f i x
      rw [hstep]
      have hne := ih.2
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi
      · have hneg : f^[i] x < 0 := ih.1.mpr hi
        have hpos : 0 < f (f^[i] x) := hneg_pos _ hneg
        have hodd : (i + 1) % 2 = 1 := by omega
        constructor
        · constructor
          · intro h; omega
          · intro h; omega
        · omega
      · have hnot : ¬ f^[i] x < 0 := by
          intro hn
          have := ih.1.mp hn
          omega
        have hpos : 0 < f^[i] x := by omega
        have hneg : f (f^[i] x) < 0 := hpos_neg _ hpos
        have heven : (i + 1) % 2 = 0 := by omega
        constructor
        · constructor
          · intro; exact heven
          · intro; exact hneg
        · omega
  exact hall
