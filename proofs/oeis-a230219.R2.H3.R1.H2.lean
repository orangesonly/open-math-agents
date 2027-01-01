import OMAReductions.R_oeis_a230219_R2_H3_R1

-- Step oeis-a230219.R2.H3.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a230219_R2_H3_R1.H2 := by
  classical
  intro M _ T A B hM hA hB
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have inner : ∀ q ∈ A,
      (∑ r ∈ B, if ((p + q + r : ℕ) : ZMod M) = (T : ZMod M) then (M : ℂ) else 0) =
      if p + q ≤ T ∧ T - (p + q) ∈ B then (M : ℂ) else 0 := by
    intro q hq
    have hequiv : ∀ r ∈ B,
        (((p + q + r : ℕ) : ZMod M) = (T : ZMod M) ↔ p + q + r = T) := by
      intro r hr
      constructor
      · intro h
        have hd : (M : ℤ) ∣ ((p + q + r : ℕ) : ℤ) - (T : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simp only [Int.cast_sub, Int.cast_natCast, h, sub_self]
        obtain ⟨z,hz⟩ := hd
        have hp' := hA p hp
        have hq' := hA q hq
        have hr' := hB r hr
        have hM0 : (0 : ℤ) < M := by omega
        by_cases hz0 : z = 0
        · subst hz0
          simp at hz
          omega
        · exfalso
          rcases lt_or_gt_of_ne hz0 with hneg | hpos
          · have hz1 : z ≤ -1 := by omega
            have hm := mul_le_mul_of_nonneg_left hz1 (le_of_lt hM0)
            push_cast at hz
            omega
          · have hz1 : 1 ≤ z := by omega
            have hm := mul_le_mul_of_nonneg_left hz1 (le_of_lt hM0)
            push_cast at hz
            omega
      · intro h
        rw [h]
    by_cases hc : p + q ≤ T ∧ T - (p + q) ∈ B
    · rw [if_pos hc, Finset.sum_eq_single (T - (p + q))]
      · apply if_pos
        congr 1
        omega
      · intro r hr hne
        rw [if_neg]
        intro h
        have := (hequiv r hr).mp h
        omega
      · intro h
        exact (h hc.2).elim
    · rw [if_neg hc]
      apply Finset.sum_eq_zero
      intro r hr
      rw [if_neg]
      intro h
      have := (hequiv r hr).mp h
      apply hc
      constructor
      · omega
      · have : T - (p + q) = r := by omega
        rw [this]
        exact hr
  rw [Finset.sum_congr rfl inner]
  rw [← Finset.sum_filter]
  simp [mul_comm]
