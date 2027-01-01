import OMAReductions.R_oeis_a016742_R2_H1_R1_H1_R1_H1_R1

-- Step oeis-a016742.R2.H1.R1.H1.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open Finset Matrix

theorem OMA.solution : OMA.R_oeis_a016742_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro n s hs hsn H hpm hrow hinner
  classical
  have hn : 0 < n := by
    have : 0 < s ^ 2 := sq_pos_of_pos hs
    omega
  let r : Fin n → ℤ := fun i => ∑ j, H i j
  let v : Fin n → ℤ := fun j => ∑ i, H i j
  have hdiag : ∀ i : Fin n, ∑ j, H i j * H i j = (n : ℤ) := by
    intro i
    have : ∀ j : Fin n, H i j * H i j = 1 := by
      intro j
      rcases hpm i j with h | h <;> simp [h]
    simp [this]
  have hexpand :
      ∑ j, (v j) ^ 2 =
        ∑ i, ∑ k, ∑ j, H i j * H k j := by
    calc
      ∑ j, (v j) ^ 2 = ∑ j, (∑ i, H i j) * (∑ k, H k j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [v, sq]
      _ = ∑ j, ∑ i, ∑ k, H i j * H k j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = ∑ i, ∑ j, ∑ k, H i j * H k j := by
        rw [Finset.sum_comm]
      _ = ∑ i, ∑ k, ∑ j, H i j * H k j := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
  have hsplit :
      ∑ i, ∑ k, ∑ j, H i j * H k j =
        ∑ _i : Fin n, (n : ℤ) + ∑ i, ∑ k ∈ ((univ : Finset (Fin n)).erase i), ∑ j, H i j * H k j := by
    calc
      ∑ i, ∑ k, ∑ j, H i j * H k j =
          ∑ i, ((∑ j, H i j * H i j) + ∑ k ∈ (univ : Finset (Fin n)).erase i, ∑ j, H i j * H k j) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← Finset.add_sum_erase univ (fun k => ∑ j, H i j * H k j) (mem_univ i)]
      _ = ∑ _i : Fin n, (n : ℤ) + ∑ i, ∑ k ∈ (univ : Finset (Fin n)).erase i, ∑ j, H i j * H k j := by
            rw [Finset.sum_add_distrib]
            simp_rw [hdiag]
  have hoff : ∑ i, ∑ k ∈ (univ : Finset (Fin n)).erase i, ∑ j, H i j * H k j ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    apply Finset.sum_nonpos
    intro k hk
    exact hinner i k (Finset.ne_of_mem_erase hk).symm
  have hnorm : ∑ j, (v j) ^ 2 ≤ (n : ℤ) * n := by
    rw [hexpand, hsplit]
    have : ∑ _i : Fin n, (n : ℤ) = (n : ℤ) * n := by simp
    linarith
  have hsumv : ∑ j, v j = ∑ i, r i := by
    simp only [v, r]
    rw [Finset.sum_comm]
  have hrlow : (n : ℤ) * s ≤ ∑ i, r i := by
    have : ∑ i : Fin n, s ≤ ∑ i, r i := Finset.sum_le_sum (fun i _ => hrow i)
    simpa using this
  have hcs : (∑ j, v j) ^ 2 ≤ (n : ℤ) * ∑ j, (v j) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := v)
  have hlow2 : ((n : ℤ) * s) ^ 2 ≤ (∑ j, v j) ^ 2 := by
    have hpos : 0 ≤ (n : ℤ) * s := by positivity
    have := hrlow
    rw [← hsumv] at this
    nlinarith
  have hupp : (n : ℤ) * ∑ j, (v j) ^ 2 ≤ (n : ℤ) * ((n : ℤ) * n) :=
    mul_le_mul_of_nonneg_left hnorm (by positivity)
  have hcube : ((n : ℤ) * s) ^ 2 = (n : ℤ) * ((n : ℤ) * n) := by
    have : (s : ℤ) ^ 2 = n := hsn
    ring_nf
    rw [← hsn]
    ring
  have heq_sum : ∑ i, r i = (n : ℤ) * s := by
    have h1 : ((n : ℤ) * s) ^ 2 ≤ (∑ j, v j) ^ 2 := hlow2
    have h2 : (∑ j, v j) ^ 2 ≤ (n : ℤ) * ∑ j, (v j) ^ 2 := hcs
    have h3 : (n : ℤ) * ∑ j, (v j) ^ 2 ≤ ((n : ℤ) * s) ^ 2 := by
      rw [hcube]
      exact hupp
    have hsEq : (∑ j, v j) ^ 2 = ((n : ℤ) * s) ^ 2 := le_antisymm (h2.trans h3) h1
    have hnonneg : 0 ≤ ∑ j, v j := by
      have : 0 ≤ (n : ℤ) * s := by positivity
      rw [← hsumv] at hrlow
      linarith
    have hns : 0 ≤ (n : ℤ) * s := by positivity
    have := (sq_eq_sq_iff_eq_or_eq_neg).mp hsEq
    rcases this with h | h
    · rw [← hsumv, h]
    · have : ∑ j, v j = 0 := by linarith
      have : (n : ℤ) * s = 0 := by linarith
      nlinarith
  have hrows : ∀ i, r i = s := by
    have hsum0 : ∑ i, (r i - s) = 0 := by
      rw [Finset.sum_sub_distrib, heq_sum]
      simp
    have hnonneg : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ r i - s := by
      intro i _
      exact sub_nonneg.mpr (hrow i)
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 i (mem_univ i)
    linarith
  have hoff0 : ∑ i, ∑ k ∈ (univ : Finset (Fin n)).erase i, ∑ j, H i j * H k j = 0 := by
    have hnormeq : ∑ j, (v j) ^ 2 = (n : ℤ) * n := by
      have h1 : ((n : ℤ) * s) ^ 2 ≤ (∑ j, v j) ^ 2 := hlow2
      have h2 : (∑ j, v j) ^ 2 ≤ (n : ℤ) * ∑ j, (v j) ^ 2 := hcs
      have h3 : (n : ℤ) * ∑ j, (v j) ^ 2 ≤ (n : ℤ) * ((n : ℤ) * n) := hupp
      have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
      have : (n : ℤ) * ∑ j, (v j) ^ 2 = (n : ℤ) * ((n : ℤ) * n) := by
        apply le_antisymm h3
        have : ((n : ℤ) * s) ^ 2 ≤ (n : ℤ) * ∑ j, (v j) ^ 2 := h1.trans h2
        rwa [hcube] at this
      exact mul_left_cancel₀ (by positivity) this
    rw [hexpand, hsplit] at hnormeq
    have : ∑ _i : Fin n, (n : ℤ) = (n : ℤ) * n := by simp
    linarith
  have horth : ∀ i k : Fin n, i ≠ k → ∑ j, H i j * H k j = 0 := by
    intro i k hik
    have hnonpos : ∀ i ∈ (univ : Finset (Fin n)),
        ∑ k ∈ (univ : Finset (Fin n)).erase i, ∑ j, H i j * H k j ≤ 0 := by
      intro i _
      apply Finset.sum_nonpos
      intro k hk
      exact hinner i k (Finset.ne_of_mem_erase hk).symm
    have hi := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hoff0 i (mem_univ i)
    have hnonpos2 : ∀ k ∈ (univ : Finset (Fin n)).erase i, ∑ j, H i j * H k j ≤ 0 := by
      intro k hk
      exact hinner i k (Finset.ne_of_mem_erase hk).symm
    have := (Finset.sum_eq_zero_iff_of_nonpos hnonpos2).mp hi k (Finset.mem_erase.mpr ⟨hik.symm, mem_univ k⟩)
    exact this
  have hcol : ∀ j, v j = s := by
    -- equality in Cauchy-Schwarz
    have hnormeq : ∑ j, (v j) ^ 2 = (n : ℤ) * n := by
      have h1 : ((n : ℤ) * s) ^ 2 ≤ (∑ j, v j) ^ 2 := hlow2
      have h2 : (∑ j, v j) ^ 2 ≤ (n : ℤ) * ∑ j, (v j) ^ 2 := hcs
      have h3 : (n : ℤ) * ∑ j, (v j) ^ 2 ≤ (n : ℤ) * ((n : ℤ) * n) := hupp
      have : (n : ℤ) * ∑ j, (v j) ^ 2 = (n : ℤ) * ((n : ℤ) * n) := by
        apply le_antisymm h3
        have : ((n : ℤ) * s) ^ 2 ≤ (n : ℤ) * ∑ j, (v j) ^ 2 := h1.trans h2
        rwa [hcube] at this
      exact mul_left_cancel₀ (by positivity) this
    have hsum : ∑ j, v j = (n : ℤ) * s := by rw [hsumv, heq_sum]
    -- variance: sum (n * v_j - sum v)^2 = 0
    have hvar :
        ∑ j : Fin n, ((n : ℤ) * v j - ∑ t, v t) ^ 2 = 0 := by
      have expand :
          ∑ j : Fin n, ((n : ℤ) * v j - ∑ t, v t) ^ 2 =
            (n : ℤ) ^ 2 * ∑ j, (v j) ^ 2
              - 2 * (n : ℤ) * (∑ t, v t) * (∑ j, v j)
              + (n : ℤ) * (∑ t, v t) ^ 2 := by
        simp_rw [sub_sq]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h1 : ∑ j : Fin n, ((n : ℤ) * v j) ^ 2 = (n : ℤ) ^ 2 * ∑ j, (v j) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        have h2 : ∑ j : Fin n, 2 * ((n : ℤ) * v j) * (∑ t, v t) =
            2 * (n : ℤ) * (∑ t, v t) * ∑ j, v j := by
          have : ∑ j : Fin n, 2 * ((n : ℤ) * v j) * (∑ t, v t) =
              (∑ j : Fin n, (n : ℤ) * v j) * (2 * ∑ t, v t) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            ring
          rw [this, ← Finset.mul_sum]
          ring
        have h3 : ∑ j : Fin n, (∑ t, v t) ^ 2 = (n : ℤ) * (∑ t, v t) ^ 2 := by simp
        rw [h1, h2, h3]
      rw [expand, hnormeq, hsum]
      have hs2 : s ^ 2 = (n : ℤ) := hsn
      ring_nf
      rw [← hs2]
      ring
    have hnonneg : ∀ j ∈ (univ : Finset (Fin n)), 0 ≤ ((n : ℤ) * v j - ∑ t, v t) ^ 2 := by
      intro j _
      exact sq_nonneg _
    intro j
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hvar j (mem_univ j)
    have hz' : (n : ℤ) * v j - ∑ t, v t = 0 := sq_eq_zero_iff.mp hz
    have : (n : ℤ) * v j = (n : ℤ) * s := by
      rw [hsum] at hz'
      linarith
    exact mul_left_cancel₀ (by positivity) this
  refine ⟨hpm, ?_, s, ?_, ?_⟩
  · ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl]
      simpa using hdiag i
    · rw [if_neg hik]
      simpa using horth i k hik
  · intro i
    exact hrows i
  · intro j
    exact hcol j
