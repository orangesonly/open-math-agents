import OMAReductions.R_oeis_a369833_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Step oeis-a369833.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open Finset Matrix

theorem OMA.solution : OMA.R_oeis_a369833_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n σ
  dsimp only
  have hpar : ∀ k : ℕ, ((Nat.nth Nat.Prime k : ℕ) : ZMod 2) = if k = 0 then 0 else 1 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [Nat.nth_prime_zero_eq_two]
      decide
    · have hp : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
      have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime k :=
        Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.pos_of_ne_zero hk)
      rw [Nat.nth_prime_zero_eq_two] at hlt
      have hodd : Nat.nth Nat.Prime k % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · omega
        · exact h
      rw [if_neg hk]
      have : ((Nat.nth Nat.Prime k : ℕ) : ZMod 2) = ((Nat.nth Nat.Prime k % 2 : ℕ) : ZMod 2) := by
        rw [ZMod.natCast_mod]
      rw [this, hodd]
      rfl
  have hmap :
      (((Matrix.of fun i j : Fin n =>
        (Nat.nth Nat.Prime (σ ⟨(i : ℕ) - j + ((j : ℕ) - i), by omega⟩ : ℕ) : ℤ)).permanent : ℤ) : ZMod 2) =
      (Matrix.of fun i j : Fin n =>
        ((Nat.nth Nat.Prime (σ ⟨(i : ℕ) - j + ((j : ℕ) - i), by omega⟩ : ℕ) : ℤ) : ZMod 2)).permanent := by
    simp only [Matrix.permanent, Int.cast_sum, Int.cast_prod, Matrix.of_apply]
  rw [hmap]
  have hentry :
      (Matrix.of fun i j : Fin n =>
        ((Nat.nth Nat.Prime (σ ⟨(i : ℕ) - j + ((j : ℕ) - i), by omega⟩ : ℕ) : ℤ) : ZMod 2)) =
      (Matrix.of fun i j : Fin n =>
        if (σ ⟨(i : ℕ) - j + ((j : ℕ) - i), by omega⟩ : ℕ) = 0 then (0 : ZMod 2) else 1) := by
    ext i j
    simp only [Matrix.of_apply]
    simpa using hpar (σ ⟨(i : ℕ) - j + ((j : ℕ) - i), by omega⟩ : ℕ)
  rw [hentry]
  rw [Matrix.permanent, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro τ _
  have hs : ((Equiv.Perm.sign τ : ℤ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  rw [hs, one_mul]
