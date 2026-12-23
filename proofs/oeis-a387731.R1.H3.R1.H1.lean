import OMAReductions.R_oeis_a387731_R1_H3_R1

theorem OMA.solution : OMA.R_oeis_a387731_R1_H3_R1.H1 := by
  intro m _ hm
  subst hm
  exact ⟨1, by decide, by simp [OMA.S_oeis_a387731.a]⟩
