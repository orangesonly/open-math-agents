import OMAReductions.R_OeisA229969_conjecture_1_R1_H2_R3_H1_R1

-- Step OeisA229969.conjecture_1.R1.H2.R3.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_OeisA229969_conjecture_1_R1_H2_R3_H1_R1.H1 := by
  intro n T S h
  classical
  let f : ℕ × ℕ → ℕ × ℕ := fun a => (a.1, n - a.1 - a.2)
  have hsub : S ⊆ T ∪ T.image f := by
    intro a ha
    rcases h a ha with haT | ⟨hf, hle⟩
    · exact Finset.mem_union_left _ haT
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(a.1, n - a.1 - a.2), hf, ?_⟩
      apply Prod.ext
      · rfl
      · dsimp [f]
        omega
  calc
    S.card ≤ (T ∪ T.image f).card := Finset.card_le_card hsub
    _ ≤ T.card + (T.image f).card := Finset.card_union_le _ _
    _ ≤ T.card + T.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * T.card := by omega
