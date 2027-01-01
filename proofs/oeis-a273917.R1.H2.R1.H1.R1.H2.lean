import OMAReductions.R_oeis_a273917_R1_H2_R1_H1_R1

-- Step oeis-a273917.R1.H2.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a273917_R1_H2_R1_H1_R1.H2 := by
  intro t f hlt
  by_contra h
  push_neg at h
  -- at most one index has a nonzero value
  have hle : (∑ u ∈ t, f u ^ 2) = (∑ u ∈ t, f u) ^ 2 := by
    let s := t.filter fun u => f u ≠ 0
    have hs : ∀ u ∈ t, u ∉ s → f u = 0 := by
      intro u hu hns
      by_contra hf
      exact hns (Finset.mem_filter.mpr ⟨hu, hf⟩)
    have hsum : ∑ u ∈ t, f u = ∑ u ∈ s, f u := by
      exact (Finset.sum_subset (Finset.filter_subset _ _) (fun u hu hns => hs u hu hns)).symm
    have hsq : ∑ u ∈ t, f u ^ 2 = ∑ u ∈ s, f u ^ 2 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro u hu hns
      simp [hs u hu hns]
    have hcard : s.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hne
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have := h a ha'.1 b hb'.1 hne ha'.2
      exact hb'.2 this
    have hone : (∑ u ∈ s, f u ^ 2) = (∑ u ∈ s, f u) ^ 2 := by
      interval_cases hc : s.card
      · have : s = ∅ := Finset.card_eq_zero.mp hc
        simp [this]
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
        simp [ha]
    rw [hsq, hsum, hone]
  omega
