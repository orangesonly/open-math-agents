import OMAReductions.R_oeis_a352478_R2_H1_R1

-- Step oeis-a352478.R2.H1.R1.H3
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open Matrix Finset

private lemma fiber_sum {n h : ℕ} (e : Fin h → Fin n) (f : Fin n → Fin h)
    (hfr : ∀ j, f j.rev = f j)
    (hef : ∀ j, e (f j) = j ∨ e (f j) = j.rev)
    (i : Fin n) (g : Fin n → ℚ) :
    (∑ l : Fin n, if f i = f l then (if l.rev = l then (2 : ℚ) else 1) * g l else 0) =
      g i + g i.rev := by
  classical
  have hsub :
      (∑ l : Fin n, if f i = f l then (if l.rev = l then (2 : ℚ) else 1) * g l else 0) =
      ∑ l ∈ ({i, i.rev} : Finset (Fin n)),
        (if l.rev = l then (2 : ℚ) else 1) * g l := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext l
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hl
        have he : e (f i) = e (f l) := congrArg e hl
        rcases hef i with hi | hi <;> rcases hef l with hl' | hl'
        · left
          exact hl'.symm.trans (he.symm.trans hi)
        · right
          have : i = l.rev := hi.symm.trans (he.trans hl')
          rw [this, Fin.rev_rev]
        · right
          exact hl'.symm.trans (he.symm.trans hi)
        · left
          have : i.rev = l.rev := hi.symm.trans (he.trans hl')
          exact (Fin.rev_injective this).symm
      · rintro (rfl | rfl)
        · rfl
        · exact (hfr i).symm
    · intro l _
      rfl
  rw [hsub]
  by_cases hi : i.rev = i
  · simp only [hi, Finset.mem_singleton, insert_eq_of_mem, Finset.sum_singleton, if_true]
    ring
  · have hi' : (i.rev).rev ≠ i.rev := by
      rw [Fin.rev_rev]
      exact Ne.symm hi
    rw [Finset.sum_pair (Ne.symm hi)]
    rw [if_neg hi, if_neg hi']
    ring

private lemma rep_weight {n h : ℕ} (e : Fin h → Fin n) (f : Fin n → Fin h)
    (hef : ∀ j, e (f j) = j ∨ e (f j) = j.rev) (j : Fin n) :
    (if (e (f j)).rev = e (f j) then (2 : ℚ) else 1) =
      (if j.rev = j then (2 : ℚ) else 1) := by
  rcases hef j with hj | hj
  · rw [hj]
  · rw [hj, Fin.rev_rev]
    by_cases hfix : j.rev = j
    · simp [hfix]
    · have : j ≠ j.rev := Ne.symm hfix
      simp [hfix, this]

theorem OMA.solution : OMA.R_oeis_a352478_R2_H1_R1.H3 := by
  intro n h e f hfe hfr hef
  dsimp only
  intro B
  let c : Fin n → ℚ := fun j => if j.rev = j then 2 else 1
  have hgroup : ∀ X : Fin n → ℚ,
      (∀ l, X l.rev = X l) →
      (∑ l : Fin n, X l) =
        ∑ k : Fin h, (if (e k).rev = e k then (1 : ℚ) else 2) * X (e k) := by
    intro X hX
    have hc : ∀ l, c l ≠ 0 := by
      intro l
      dsimp [c]
      split_ifs <;> norm_num
    calc
      (∑ l : Fin n, X l) =
          ∑ k : Fin h, ∑ l : Fin n, if k = f l then X l else 0 := by
            rw [Finset.sum_comm]
            simp
      _ = ∑ k : Fin h, (if (e k).rev = e k then (1 : ℚ) else 2) * X (e k) := by
        apply Finset.sum_congr rfl
        intro k _
        have hf := fiber_sum e f hfr hef (e k) (fun l => X l / c l)
        rw [hfe] at hf
        have heq :
            (∑ l : Fin n, if k = f l then X l else 0) =
            ∑ l : Fin n, if k = f l then
              (if l.rev = l then (2 : ℚ) else 1) * (X l / c l) else 0 := by
          apply Finset.sum_congr rfl
          intro l _
          by_cases hkf : k = f l
          · rw [if_pos hkf, if_pos hkf]
            change X l = c l * (X l / c l)
            field_simp [hc l]
          · rw [if_neg hkf, if_neg hkf]
        rw [heq, hf, hX]
        dsimp [c]
        rw [Fin.rev_rev]
        by_cases hk : (e k).rev = e k
        · simp [hk]
          try ring
        · have hk' : e k ≠ (e k).rev := Ne.symm hk
          simp [hk, hk']
          try ring

  have hcrev : ∀ j : Fin n, c j.rev = c j := by
    intro j
    dsimp [c]
    rw [Fin.rev_rev]
    by_cases hj : j.rev = j
    · simp [hj]
    · have hj' : j ≠ j.rev := Ne.symm hj
      simp [hj, hj']

  change (∑ i : Fin n, ∑ j : Fin n, (B (f i) (f j) * c j) ^ 2) =
    ∑ i, ∑ j, (if (e i).rev = e i then (1 : ℚ) else 2) *
      (if (e j).rev = e j then (1 : ℚ) else 2) *
      (B i j * c (e j)) ^ 2
  rw [hgroup (fun i => ∑ j : Fin n, (B (f i) (f j) * c j) ^ 2)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [hgroup (fun j => (B (f (e i)) (f j) * c j) ^ 2)]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hfe, hfe]
      ring
    · intro j
      change (B (f (e i)) (f j.rev) * c j.rev) ^ 2 =
        (B (f (e i)) (f j) * c j) ^ 2
      rw [hfr, hcrev]
  · intro i
    change (∑ j : Fin n, (B (f i.rev) (f j) * c j) ^ 2) =
      ∑ j : Fin n, (B (f i) (f j) * c j) ^ 2
    simp only [hfr]
