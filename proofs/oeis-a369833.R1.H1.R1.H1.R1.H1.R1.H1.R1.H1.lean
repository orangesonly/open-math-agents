import OMAReductions.R_oeis_a369833_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Step oeis-a369833.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open Finset

theorem OMA.solution : OMA.R_oeis_a369833_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n M
  classical
  have expand : ∀ s : Finset (Fin n),
      (∏ i, ∑ j ∈ sᶜ, M j i) =
        ∑ f : Fin n → Fin n,
          if s ⊆ (univ.image f)ᶜ then ∏ i, M (f i) i else 0 := by
    intro s
    have hinner : ∀ i : Fin n,
        (∑ j ∈ sᶜ, M j i) = ∑ j : Fin n, if j ∉ s then M j i else 0 := by
      intro i
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    simp_rw [hinner]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hs : s ⊆ (univ.image f)ᶜ
    · rw [if_pos hs]
      apply Finset.prod_congr rfl
      intro i _
      rw [if_pos]
      intro hi
      have := hs hi
      simp only [mem_compl, mem_image, mem_univ, true_and, not_exists] at this
      exact this i rfl
    · rw [if_neg hs]
      have hex : ∃ i, f i ∈ s := by
        by_contra hn
        push Not at hn
        apply hs
        intro j hj
        simp only [mem_compl, mem_image, mem_univ, true_and, not_exists]
        intro i hi
        exact hn i (hi ▸ hj)
      obtain ⟨i, hi⟩ := hex
      apply Finset.prod_eq_zero (mem_univ i)
      simp [hi]
  symm
  simp_rw [expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have coeff : ∀ f : Fin n → Fin n,
      (∑ s ∈ (univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ s.card * (if s ⊆ (univ.image f)ᶜ then ∏ i, M (f i) i else 0)) =
      if Function.Surjective f then ∏ i, M (f i) i else 0 := by
    intro f
    have hfilter :
        (univ : Finset (Fin n)).powerset.filter (fun s => s ⊆ (univ.image f)ᶜ) =
          ((univ.image f)ᶜ).powerset := by
      ext s
      simp
    calc
      _ = ∑ s ∈ (univ : Finset (Fin n)).powerset,
          (if s ⊆ (univ.image f)ᶜ then (-1 : ℤ) ^ s.card else 0) *
            (∏ i, M (f i) i) := by
          apply Finset.sum_congr rfl
          intro s _
          split_ifs <;> simp
      _ = (∑ s ∈ ((univ.image f)ᶜ).powerset, (-1 : ℤ) ^ s.card) *
            (∏ i, M (f i) i) := by
          rw [← Finset.sum_mul, ← Finset.sum_filter, hfilter]
      _ = _ := by
          rw [Finset.sum_powerset_neg_one_pow_card]
          have heq : (univ.image f)ᶜ = ∅ ↔ Function.Surjective f := by
            rw [Finset.compl_eq_empty_iff]
            constructor
            · intro h j
              have : j ∈ univ.image f := by rw [h]; exact mem_univ j
              simpa using this
            · intro h
              ext j
              simp only [mem_image, mem_univ, true_and, iff_true]
              exact h j
          simp [heq]
  simp_rw [coeff]
  rw [← Finset.sum_filter]
  unfold Matrix.permanent
  symm
  refine Finset.sum_bij (s := (univ : Finset (Equiv.Perm (Fin n))))
    (fun σ _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    simp only [mem_filter, mem_univ, true_and]
    exact σ.surjective
  · intro σ _ τ _ h
    exact Equiv.ext (congrFun h)
  · intro f hf
    have hsur : Function.Surjective f := (mem_filter.mp hf).2
    have hbij : Function.Bijective f :=
      Finite.surjective_iff_bijective.mp hsur
    exact ⟨Equiv.ofBijective f hbij, mem_univ _, rfl⟩
  · intro σ _
    rfl
