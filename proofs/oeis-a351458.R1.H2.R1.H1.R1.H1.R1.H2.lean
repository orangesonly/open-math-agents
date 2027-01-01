import OMAReductions.R_oeis_a351458_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a351458.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open ArithmeticFunction Finset

theorem OMA.solution : OMA.R_oeis_a351458_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro p j hp hp3
  have h3 : 3 ∣ p^2+p+1 := by
    have hpk : p = 3*(p/3)+1 := by omega
    refine ⟨3*((p/3)*((p/3)+1))+1, ?_⟩
    conv_lhs => rw [hpk]
    ring
  have hmul : 3*((p^2+p+1)/3) = p^2+p+1 := Nat.mul_div_cancel' h3
  dsimp only
  constructor
  · by_contra h
    have hz : (p^2+p+1)/3 = 0 := by omega
    rw [hz] at hmul
    omega
  · rw [sigma_one_apply_prime_pow hp, hmul]
    clear hmul h3 hp3 hp
    induction j with
    | zero =>
      simp [Finset.sum_range_succ]
      ring
    | succ j ih =>
      have e1 : 3*(j+1)+2+1 = (3*j+2+1)+3 := by omega
      rw [e1]
      simp only [Finset.sum_range_succ] at ih ⊢
      rw [show 3 * j + 2 + 1 + 2 = (3*j+2+1)+1+1 by omega]
      rw [ih]
      have a1 : p^(3*j+2+1) = p^(3*(j+1)) := by congr 1
      have a2 : p^(3*j+2+1+1) = p^(3*(j+1))*p := by rw [pow_succ, a1]
      have a3 : p^(3*j+2+1+1+1) = p^(3*(j+1))*p^2 := by rw [pow_succ, a2]; ring
      rw [a3, a2, a1]
      ring
