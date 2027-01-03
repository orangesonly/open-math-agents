import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R1_H1_R1

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H1.R1.H1.R1.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R4.H1.R4.H2.R3.H3.R4.H1.R1.H1.R1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)
-- H2 := ∀ (α : Type) [Fintype α] (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (D B : ℚ), 0 < D → (∀ x, P x → Q x) → ((@Finset.filter α Q _ Finset.univ).card : ℚ) / D < B → ((@Finset.filter α P _ Finset.univ).card : ℚ) / D < B

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R1_H1_R1.H2 := by
  intro α _ P Q _ _ D B hD hPQ hQ
  refine lt_of_le_of_lt ?_ hQ
  apply div_le_div_of_nonneg_right _ hD.le
  exact_mod_cast Finset.card_le_card (show Finset.univ.filter P ⊆ Finset.univ.filter Q from
    fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ x, hPQ x (Finset.mem_filter.1 hx).2⟩)
