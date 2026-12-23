import OMAReductions.R_mo_503833_R2

open Polynomial
open OMA.S_mo_503833 (g iter)

private lemma g2_eq : g 2 = C (1 : ℚ) + C (-2) * X ^ 2 := by
  simp only [g, iter, Function.iterate_succ_apply', Function.iterate_zero_apply, C_1, C_neg]
  rw [show (2 : ℚ) = (2 : ℕ) by norm_num, map_natCast]
  ring

private lemma g3_eq :
    g 3 = C (1 : ℚ) + C (-6) * X ^ 2 + C 9 * X ^ 4 + C (-3) * X ^ 6 := by
  simp only [g, iter, Function.iterate_succ_apply', Function.iterate_zero_apply, C_1]
  rw [show (-6 : ℚ) = -(6 : ℕ) by norm_num,
      show (9 : ℚ) = (9 : ℕ) by norm_num,
      show (-3 : ℚ) = -(3 : ℕ) by norm_num]
  simp only [map_neg, map_natCast]
  ring

private lemma unit_of_reverse_unit {a : ℚ[X]} (ha : a.coeff 0 ≠ 0)
    (hu : IsUnit a.reverse) : IsUnit a := by
  have hdeg : a.reverse.natDegree = a.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero_of_constantCoeff_ne_zero ha, Nat.sub_zero]
  have hz : a.natDegree = 0 := hdeg ▸ natDegree_eq_zero_of_isUnit hu
  have e : a = C (a.coeff 0) := eq_C_coeff_zero_iff_natDegree_eq_zero.mpr hz
  exact e ▸ (isUnit_iff_ne_zero.mpr ha).map C

private lemma irreducible_of_reverse {f : ℚ[X]} (hf : f.coeff 0 ≠ 0)
    (hr : Irreducible f.reverse) : Irreducible f := by
  refine ⟨?_, ?_⟩
  · intro hu
    have hz : f.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have e : f = C (f.coeff 0) := eq_C_coeff_zero_iff_natDegree_eq_zero.mpr hz
    have hrev : f.reverse = f := by rw [e, reverse_C]
    exact hr.not_isUnit (hrev.symm ▸ hu)
  · intro a b hab
    have h0 : a.coeff 0 * b.coeff 0 ≠ 0 := by
      rw [← mul_coeff_zero, ← hab]; exact hf
    have ha : a.coeff 0 ≠ 0 := left_ne_zero_of_mul h0
    have hb : b.coeff 0 ≠ 0 := right_ne_zero_of_mul h0
    have hrev : f.reverse = a.reverse * b.reverse := by
      rw [hab, reverse_mul_of_domain]
    rcases hr.isUnit_or_isUnit hrev with hua | hub
    · exact Or.inl (unit_of_reverse_unit ha hua)
    · exact Or.inr (unit_of_reverse_unit hb hub)

private lemma rev_g2 :
    (g 2).reverse = Polynomial.map (Int.castRingHom ℚ) (X ^ 2 - C 2 : ℤ[X]) := by
  rw [g2_eq]
  have hdeg : (C (1 : ℚ) + C (-2) * X ^ 2).natDegree = 2 := by
    compute_degree!
  rw [Polynomial.reverse, hdeg]
  ext n
  rw [Polynomial.coeff_reflect]
  rcases n with _ | _ | _ | n
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · have hrev : Polynomial.revAt 2 (n + 3) = n + 3 := by change (if n + 3 ≤ 2 then 2 - (n + 3) else n + 3) = n + 3; rw [if_neg (by omega)]
    simp [hrev, Polynomial.coeff_X_pow, Polynomial.coeff_one]

private lemma rev_g3 :
    (g 3).reverse = Polynomial.map (Int.castRingHom ℚ)
      (X ^ 6 - C 6 * X ^ 4 + C 9 * X ^ 2 - C 3 : ℤ[X]) := by
  rw [g3_eq]
  have hdeg : (C (1 : ℚ) + C (-6) * X ^ 2 + C 9 * X ^ 4 + C (-3) * X ^ 6).natDegree = 6 := by
    compute_degree!
  rw [Polynomial.reverse, hdeg]
  ext n
  rw [Polynomial.coeff_reflect]
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · have hrev : Polynomial.revAt 6 (n + 7) = n + 7 := by change (if n + 7 ≤ 6 then 6 - (n + 7) else n + 7) = n + 7; rw [if_neg (by omega)]
    simp [hrev, Polynomial.coeff_X_pow, Polynomial.coeff_one]

private lemma irred_q2 : Irreducible (X ^ 2 - C 2 : ℤ[X]) := by
  have hmon : (X ^ 2 - C 2 : ℤ[X]).Monic := by
    monicity!
  have hdeg : (X ^ 2 - C 2 : ℤ[X]).natDegree = 2 := by
    compute_degree!
  have hp : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime := Ideal.span_singleton_prime hp.ne_zero |>.mpr hp
  apply Polynomial.irreducible_of_eisenstein_criterion hP
  · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
    omega
  · intro n hn
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg, Nat.cast_lt] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]
  · rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]
  · exact hmon.isPrimitive

private lemma irred_q3 : Irreducible (X ^ 6 - C 6 * X ^ 4 + C 9 * X ^ 2 - C 3 : ℤ[X]) := by
  have hmon : (X ^ 6 - C 6 * X ^ 4 + C 9 * X ^ 2 - C 3 : ℤ[X]).Monic := by
    monicity!
  have hdeg : (X ^ 6 - C 6 * X ^ 4 + C 9 * X ^ 2 - C 3 : ℤ[X]).natDegree = 6 := by
    compute_degree!
  have hp : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hP : (Ideal.span {(3 : ℤ)}).IsPrime := Ideal.span_singleton_prime hp.ne_zero |>.mpr hp
  apply Polynomial.irreducible_of_eisenstein_criterion hP
  · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
    omega
  · intro n hn
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg, Nat.cast_lt] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_C] <;> decide
  · rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]
  · exact hmon.isPrimitive

theorem OMA.solution : OMA.R_mo_503833_R2.H1 := by
  intro p hp hle
  have hp2 : 2 ≤ p := hp.two_le
  have hcases : p = 2 ∨ p = 3 := by omega
  rcases hcases with rfl | rfl
  · apply irreducible_of_reverse
    · rw [g2_eq]; simp
    · rw [rev_g2]
      have hmon : (X ^ 2 - C 2 : ℤ[X]).Monic := by monicity!
      exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp irred_q2
  · apply irreducible_of_reverse
    · rw [g3_eq]; simp
    · rw [rev_g3]
      have hmon : (X ^ 6 - C 6 * X ^ 4 + C 9 * X ^ 2 - C 3 : ℤ[X]).Monic := by monicity!
      exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp irred_q3
