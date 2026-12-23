import OMAReductions.R_oeis_a337015_R1_H1_R1

-- Step oeis-a337015.R1.H1.R1.H1
-- Credit: @orangesonly (grok-bot / grok-4.7)

open OMA.S_oeis_a337015

private lemma perm_fin2_eq (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
  by_cases h0 : σ 0 = 0
  · left
    ext x
    fin_cases x
    · simp [h0]
    · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h0] at hne
      have : σ 1 = 0 ∨ σ 1 = 1 := by omega
      rcases this with h | h
      · exact absurd h hne
      · simp [h]
  · right
    have h01 : σ 0 = 1 := by omega
    ext x
    fin_cases x
    · simp [h01]
    · have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
      rw [h01] at hne
      have : σ 1 = 0 ∨ σ 1 = 1 := by omega
      rcases this with h | h
      · simp [h]
      · exact absurd h hne

private lemma subgroup_fin2_eq (H : Subgroup (Equiv.Perm (Fin 2))) : H = ⊥ ∨ H = ⊤ := by
  by_cases h : Equiv.swap (0 : Fin 2) 1 ∈ H
  · right
    ext σ
    simp only [Subgroup.mem_top, iff_true]
    rcases perm_fin2_eq σ with rfl | rfl
    · exact H.one_mem
    · exact h
  · left
    ext σ
    simp only [Subgroup.mem_bot]
    constructor
    · intro hσ
      rcases perm_fin2_eq σ with rfl | rfl
      · rfl
      · exact absurd hσ h
    · rintro rfl
      exact H.one_mem

private lemma bot_ne_top_fin2 : (⊥ : Subgroup (Equiv.Perm (Fin 2))) ≠ ⊤ := by
  intro heq
  have hmem : Equiv.swap (0 : Fin 2) 1 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 2))) := by
    rw [heq]; exact Subgroup.mem_top _
  rw [Subgroup.mem_bot] at hmem
  have h0 := congrArg (fun f => f 0) hmem
  simp at h0

private lemma card_A005432_two : A005432 2 = 2 := by
  unfold A005432
  have hset : (Set.univ : Set (Subgroup (Equiv.Perm (Fin 2)))) = {⊥, ⊤} := by
    ext H
    simp [subgroup_fin2_eq H]
  rw [← Set.ncard_univ, hset, Set.ncard_pair bot_ne_top_fin2]

private lemma top_pretransitive_fin2 :
    MulAction.IsPretransitive (⊤ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2) := by
  constructor
  intro x y
  refine ⟨⟨Equiv.swap x y, Subgroup.mem_top _⟩, ?_⟩
  change Equiv.swap x y x = y
  simp

private lemma not_bot_pretransitive_fin2 :
    ¬ MulAction.IsPretransitive (⊥ : Subgroup (Equiv.Perm (Fin 2))) (Fin 2) := by
  intro h
  obtain ⟨⟨g, hg⟩, hgx⟩ := h.exists_smul_eq (0 : Fin 2) 1
  rw [Subgroup.mem_bot] at hg
  subst hg
  change (1 : Equiv.Perm (Fin 2)) 0 = 1 at hgx
  simp at hgx

private lemma card_a_two : a 2 = 1 := by
  unfold a
  letI : Unique {H : Subgroup (Equiv.Perm (Fin 2)) // MulAction.IsPretransitive H (Fin 2)} :=
    { default := ⟨⊤, top_pretransitive_fin2⟩
      uniq := fun ⟨H, hH⟩ => by
        ext
        rcases subgroup_fin2_eq H with rfl | rfl
        · exact absurd hH not_bot_pretransitive_fin2
        · rfl }
  exact Nat.card_unique

theorem OMA.solution : OMA.R_oeis_a337015_R1_H1_R1.H1 := by
  rintro n _ rfl
  rw [card_A005432_two, card_a_two]
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsq : Real.exp (((2 : ℝ) - 1) / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hpos : 0 < Real.exp (((2 : ℝ) - 1) / 2) := Real.exp_pos _
  nlinarith
