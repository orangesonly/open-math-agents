import OMAReductions.R_oeis_a108519_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a108519.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a108519_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro N q y hqfact hq8 heq r hr hrN hrq
  have hq : q.Prime := hqfact.out
  have hq2 : q ≠ 2 := by omega
  have hq4 : q % 4 = 3 := by omega
  by_cases hr2 : r = 2
  · subst r
    change legendreSym q 2 = 1
    rw [legendreSym.at_two hq2, ZMod.χ₈_nat_mod_eight, hq8]
    decide
  · have : Fact r.Prime := ⟨hr⟩
    have hr4 : r % 4 = 1 ∨ r % 4 = 3 := by
      rcases hr.eq_two_or_odd with h | h
      · exact False.elim (hr2 h)
      · omega
    have hrdiv : r ∣ y^2+q := by
      rw [heq]
      exact Nat.dvd_factorial hr.pos hrN
    have hz : (y : ZMod r)^2 + (q : ZMod r) = 0 := by
      have := (ZMod.natCast_eq_zero_iff (y^2+q) r).mpr hrdiv
      push_cast at this
      exact this
    have hq0 : ((q : ℤ) : ZMod r) ≠ 0 := by
      intro h
      have hd : r ∣ q := by
        apply (ZMod.natCast_eq_zero_iff q r).mp
        simpa using h
      have := (Nat.prime_dvd_prime_iff_eq hr hq).mp hd
      omega
    have hy0 : ((y : ℤ) : ZMod r) ≠ 0 := by
      intro h
      apply hq0
      have hy' : (y : ZMod r) = 0 := by simpa using h
      rw [hy'] at hz
      simpa using hz
    have hcong : legendreSym r (q : ℤ) = legendreSym r (-(y : ℤ)^2) := by
      unfold legendreSym
      congr 1
      push_cast
      linear_combination hz
    have hval : legendreSym r (q : ℤ) = ZMod.χ₄ r := by
      rw [hcong, legendreSym.at_neg hr2, legendreSym.sq_one' r hy0, mul_one]
    rcases hr4 with h | h
    · rw [legendreSym.quadratic_reciprocity_one_mod_four h hq2, hval]
      exact ZMod.χ₄_nat_one_mod_four h
    · rw [legendreSym.quadratic_reciprocity_three_mod_four h hq4, hval]
      rw [ZMod.χ₄_nat_three_mod_four h]
      norm_num
