import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

-- Step Erdos723.erdos_723.variants.leq_11.R2.H1: hypothesis H1 of reduction Erdos723.erdos_723.variants.leq_11.R2
-- Credit: @orangesonly
-- H1 := ∀ n : ℕ, 1 < n → n ≤ 11 → IsPrimePow n ∨ n = 6 ∨ n = 10

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n h1 h2
  interval_cases n
  · exact Or.inl (isPrimePow_nat_iff _ |>.mpr ⟨2, 1, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inl (isPrimePow_nat_iff _ |>.mpr ⟨3, 1, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inl (isPrimePow_nat_iff _ |>.mpr ⟨2, 2, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inl (isPrimePow_nat_iff _ |>.mpr ⟨5, 1, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (isPrimePow_nat_iff _ |>.mpr ⟨7, 1, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inl (isPrimePow_nat_iff _ |>.mpr ⟨2, 3, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inl (isPrimePow_nat_iff _ |>.mpr ⟨3, 2, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (isPrimePow_nat_iff _ |>.mpr ⟨11, 1, by norm_num, by norm_num, by norm_num⟩)
