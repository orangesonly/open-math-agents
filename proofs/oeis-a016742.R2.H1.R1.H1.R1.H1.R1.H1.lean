import OMAReductions.R_oeis_a016742_R2_H1_R1_H1_R1_H1_R1

-- Step oeis-a016742.R2.H1.R1.H1.R1.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open Finset
open scoped symmDiff

theorem OMA.solution : OMA.R_oeis_a016742_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro n A B
  classical
  have hterm : ∀ j : Fin n,
      (if j ∈ A then (-1 : ℤ) else 1) * (if j ∈ B then (-1 : ℤ) else 1) =
        1 - 2 * (if j ∈ A ∆ B then (1 : ℤ) else 0) := by
    intro j
    by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;>
      simp [hA, hB, Finset.mem_symmDiff]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcard : (∑ j : Fin n, if j ∈ A ∆ B then (1 : ℤ) else 0) = ((A ∆ B).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  rw [hcard]
  simp
