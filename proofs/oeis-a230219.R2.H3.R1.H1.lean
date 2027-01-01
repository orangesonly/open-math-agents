import OMAReductions.R_oeis_a230219_R2_H3_R1

-- Step oeis-a230219.R2.H3.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

private lemma triple_expand (A B : Finset ℕ) (X : ℂ) (u v : ℕ → ℂ) :
    ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ B, X * u p * u q * v r =
    X * ((∑ p ∈ A, u p) * (∑ q ∈ A, u q)) * (∑ r ∈ B, v r) := by
  calc
    _ = ∑ p ∈ A, ∑ q ∈ A, (X * u p * u q) * ∑ r ∈ B, v r := by
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      exact (Finset.mul_sum _ _ _).symm
    _ = ∑ p ∈ A, (∑ q ∈ A, X * u p * u q) * ∑ r ∈ B, v r := by
      apply Finset.sum_congr rfl; intro p _
      exact (Finset.sum_mul _ _ _).symm
    _ = (∑ p ∈ A, ∑ q ∈ A, X * u p * u q) * ∑ r ∈ B, v r :=
      (Finset.sum_mul _ _ _).symm
    _ = (X * ∑ p ∈ A, ∑ q ∈ A, u p * u q) * ∑ r ∈ B, v r := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      ring
    _ = _ := by rw [Finset.sum_mul_sum]

theorem OMA.solution : OMA.R_oeis_a230219_R2_H3_R1.H1 := by
  intro M _ T A B
  dsimp only
  have horth (t : ZMod M) :
      ∑ k : ZMod M, ZMod.stdAddChar (t * k) = if t = 0 then (M : ℂ) else 0 := by
    split_ifs with h
    · simp [h]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M h)
  have expand (k : ZMod M) :
      ZMod.stdAddChar ((T : ZMod M) * k) *
        (∑ p ∈ A, ZMod.stdAddChar (-((p : ZMod M) * k))) ^ 2 *
        (∑ r ∈ B, ZMod.stdAddChar (-((r : ZMod M) * k))) =
      ∑ p ∈ A, ∑ q ∈ A, ∑ r ∈ B,
        ZMod.stdAddChar (((T : ZMod M) - ((p + q + r : ℕ) : ZMod M)) * k) := by
    rw [pow_two, ← triple_expand]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    apply Finset.sum_congr rfl; intro r _
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro q _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro r _
  rw [horth]
  simp [sub_eq_zero, eq_comm]
