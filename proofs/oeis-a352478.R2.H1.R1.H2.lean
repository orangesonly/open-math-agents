import OMAReductions.R_oeis_a352478_R2_H1_R1

-- Step oeis-a352478.R2.H1.R1.H2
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

theorem OMA.solution : OMA.R_oeis_a352478_R2_H1_R1.H2 := by
  intro n h e f A hfe hfr hef hA
  dsimp only
  let c : Fin n → ℚ := fun j => if j.rev = j then 2 else 1
  let U : Matrix (Fin h) (Fin n) ℚ := Matrix.of fun k l => if k = f l then c l else 0
  let V : Matrix (Fin n) (Fin h) ℚ := Matrix.of fun l k => if l = e k then 1 / c (e k) else 0
  have hc0 : ∀ j, c j ≠ 0 := by
    intro j
    dsimp [c]
    split_ifs <;> norm_num
  have hU : ∀ (k : Fin h) (g : Fin n → ℚ),
      (∑ l, U k l * g l) = g (e k) + g (e k).rev := by
    intro k g
    have hf := fiber_sum e f hfr hef (e k) g
    rw [hfe] at hf
    rw [← hf]
    apply Finset.sum_congr rfl
    intro l _
    dsimp [U, c]
    split_ifs <;> simp
  refine ⟨U, V, ?_, ?_, ?_, ?_⟩
  · ext k l
    simp only [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e l)]
    · dsimp [U, V]
      simp only [if_true, hfe]
      by_cases hkl : k = l
      · subst l
        simp [hc0]
      · simp [hkl]
    · intro b _ hb
      dsimp [V]
      simp [hb]
    · simp
  · ext k j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [hU k (fun l => A l j)]
    rw [Finset.sum_eq_single (f j)]
    · dsimp [U]
      simp only [if_true]
      have hw : c (e (f j)) = c j := rep_weight e f hef j
      change (A (e k) (e (f j)) + A (e k).rev (e (f j))) / c (e (f j)) * c j = _
      rw [hw, div_mul_cancel₀ _ (hc0 j)]
      rcases hef j with hj | hj
      · rw [hj]
      · rw [hj]
        have h1 : A (e k) j.rev = A (e k).rev j := by
          have := hA (e k).rev j
          simpa only [Fin.rev_rev] using this
        have h2 : A (e k).rev j.rev = A (e k) j := hA (e k) j
        rw [h1, h2, add_comm]
    · intro b _ hb
      dsimp [U]
      simp [hb]
    · simp
  · intro B i j
    simp only [Matrix.mul_apply]
    have hf := fiber_sum e f hfr hef i (fun l => B l j)
    rw [← hf]
    apply Finset.sum_congr rfl
    intro l _
    dsimp [U, c]
    split_ifs <;> simp
  · intro B i j
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single (f j)]
    · dsimp [U, c]
      simp
    · intro b _ hb
      dsimp [U]
      simp [hb]
    · simp
