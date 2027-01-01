import OMAReductions.R_oeis_a300002_R2_H2_R1_H2_R1

-- Step oeis-a300002.R2.H2.R1.H2.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open Polynomial

theorem OMA.solution : OMA.R_oeis_a300002_R2_H2_R1_H2_R1.H2 := by
  intro a y i j n hij hjn hy h
  have hne : i ≠ j := ne_of_lt hij
  have hijQ : (i : ℚ) < (j : ℚ) := by exact_mod_cast hij
  have hjnQ : (j : ℚ) < (n : ℚ) := by exact_mod_cast hjn
  have hyQ : (y : ℚ) < (a j : ℚ) := by exact_mod_cast hy
  have h1 : (i : ℚ) - (j : ℚ) ≠ 0 := sub_ne_zero.mpr (ne_of_lt hijQ)
  have h2 : (j : ℚ) - (i : ℚ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hijQ)
  rw [Lagrange.interpolate_apply, Finset.sum_pair hne] at h
  simp only [Lagrange.basis_pair_left hne, Lagrange.basis_pair_right hne,
    Lagrange.basisDivisor, eval_add, eval_mul, eval_C, eval_sub, eval_X] at h
  have heq : ((j : ℚ) - (i : ℚ)) * ((a j : ℚ) - (y : ℚ)) =
      ((a i : ℚ) - (a j : ℚ)) * ((n : ℚ) - (j : ℚ)) := by
    rw [← h]
    field_simp
    ring
  have hpos : 0 < ((a i : ℚ) - (a j : ℚ)) * ((n : ℚ) - (j : ℚ)) := by
    rw [← heq]
    exact mul_pos (sub_pos.mpr hijQ) (sub_pos.mpr hyQ)
  have hdiff : 0 < (a i : ℚ) - (a j : ℚ) := by
    by_contra hn
    have : ((a i : ℚ) - (a j : ℚ)) * ((n : ℚ) - (j : ℚ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (le_of_lt (sub_pos.mpr hjnQ))
    linarith
  have hai : a j < a i := by
    have : (a j : ℚ) < (a i : ℚ) := sub_pos.mp hdiff
    exact_mod_cast this
  refine ⟨hai, ?_⟩
  have hz : (((j-i)*(a j-y) : ℕ) : ℚ) = (((a i-a j)*(n-j) : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub (le_of_lt hij), Nat.cast_sub (le_of_lt hy),
      Nat.cast_sub (le_of_lt hai), Nat.cast_sub (le_of_lt hjn)]
    exact heq
  exact_mod_cast hz
