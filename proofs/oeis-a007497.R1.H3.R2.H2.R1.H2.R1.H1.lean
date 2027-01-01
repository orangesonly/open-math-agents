import OMAReductions.R_oeis_a007497_R1_H3_R2_H2_R1_H2_R1

-- Step oeis-a007497.R1.H3.R2.H2.R1.H2.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open ZMod

private lemma neg_three_not_square {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hmod : q % 3 = 2) : ¬ IsSquare (-3 : ZMod q) := by
  intro hs
  have hne : ((-3 : ℤ) : ZMod q) ≠ 0 := by
    intro hz
    have hd : (q : ℤ) ∣ 3 := by
      have : (q : ℤ) ∣ (-3) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-3) q).mp (by simpa using hz)
      exact (dvd_neg).mp this
    have : q ∣ 3 := by exact_mod_cast hd
    have := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp this
    exact hq3 this
  have h1 : legendreSym q (-3) = 1 := (legendreSym.eq_one_iff (p := q) hne).mpr (by simpa using hs)
  have hmul : legendreSym q (-3) = legendreSym q (-1) * legendreSym q 3 := by
    rw [← legendreSym.mul]
    norm_num
  have hodd : q % 2 = 1 := (Nat.Prime.eq_two_or_odd (Fact.out : q.Prime)).resolve_left hq2
  have hrec : legendreSym q 3 = (-1 : ℤ) ^ (q / 2) * legendreSym 3 q := by
    have := legendreSym.quadratic_reciprocity' (p := 3) (q := q) (by decide) hq2
    simpa using this
  have hq3z : ((q : ℤ) : ZMod 3) = 2 := by
    have : (q : ZMod 3) = (q % 3 : ℕ) := by rw [ZMod.natCast_mod]
    have : (q : ZMod 3) = 2 := by rw [this, hmod]; rfl
    simpa using this
  have hleg3 : legendreSym 3 (q : ℤ) = -1 := by
    have hne3 : ((q : ℤ) : ZMod 3) ≠ 0 := by
      rw [hq3z]; decide
    have hns : ¬ IsSquare ((q : ℤ) : ZMod 3) := by
      rw [hq3z]; decide
    have hv := legendreSym.eq_one_or_neg_one (p := 3) hne3
    rcases hv with h | h
    · exact (hns ((legendreSym.eq_one_iff (p := 3) hne3).mp h)).elim
    · exact h
  have hsign : legendreSym q (-1) = (-1 : ℤ) ^ (q / 2) := by
    rw [legendreSym.at_neg_one hq2, χ₄_eq_neg_one_pow hodd]
  have hsq : ((-1 : ℤ) ^ (q / 2)) * ((-1 : ℤ) ^ (q / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have : legendreSym q (-3) = -1 := by
    rw [hmul, hsign, hrec, hleg3]
    linear_combination -hsq
  rw [this] at h1
  norm_num at h1

private lemma dvd_both_of_dvd_form {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (hmod : q % 3 = 2) {x y : ℤ}
    (h : (q : ℤ) ∣ x ^ 2 + x * y + y ^ 2) : (q : ℤ) ∣ x ∧ (q : ℤ) ∣ y := by
  have hq3 : q ≠ 3 := by omega
  by_cases hy : (q : ℤ) ∣ y
  · have hx2 : (q : ℤ) ∣ x ^ 2 := by
      have : (q : ℤ) ∣ x * y := dvd_mul_of_dvd_right hy x
      have hy2 : (q : ℤ) ∣ y ^ 2 := dvd_pow hy (by decide)
      have hdvd := dvd_sub (dvd_sub h this) hy2
      have heq : x ^ 2 + x * y + y ^ 2 - x * y - y ^ 2 = x ^ 2 := by ring
      rwa [heq] at hdvd
    have hx : (q : ℤ) ∣ x := (Nat.prime_iff_prime_int.mp Fact.out).dvd_of_dvd_pow hx2
    exact ⟨hx, hy⟩
  · exfalso
    have hy0 : (y : ZMod q) ≠ 0 := by
      intro hz
      exact hy ((ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp hz)
    have hform : ((x ^ 2 + x * y + y ^ 2 : ℤ) : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr h
    have h4 : (4 : ZMod q) * ((x : ZMod q) ^ 2 + (x : ZMod q) * y + (y : ZMod q) ^ 2) = 0 := by
      have : ((x : ZMod q) ^ 2 + (x : ZMod q) * y + (y : ZMod q) ^ 2) = 0 := by
        simpa using hform
      rw [this, mul_zero]
    have hid : (2 * (x : ZMod q) + y) ^ 2 + 3 * (y : ZMod q) ^ 2 =
        4 * ((x : ZMod q) ^ 2 + (x : ZMod q) * y + (y : ZMod q) ^ 2) := by ring
    have hsq : (2 * (x : ZMod q) + y) ^ 2 = -3 * (y : ZMod q) ^ 2 := by
      linear_combination hid + h4
    have hyinv : (y : ZMod q) * (y : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ hy0
    have : ((2 * (x : ZMod q) + y) * (y : ZMod q)⁻¹) ^ 2 = -3 := by
      calc
        ((2 * (x : ZMod q) + y) * (y : ZMod q)⁻¹) ^ 2
            = (2 * (x : ZMod q) + y) ^ 2 * ((y : ZMod q)⁻¹) ^ 2 := by ring
        _ = (-3 * (y : ZMod q) ^ 2) * ((y : ZMod q)⁻¹) ^ 2 := by rw [hsq]
        _ = -3 * ((y : ZMod q) * (y : ZMod q)⁻¹) ^ 2 := by ring
        _ = -3 := by rw [hyinv]; ring
    refine neg_three_not_square hq2 hq3 hmod ⟨(2 * (x : ZMod q) + y) * (y : ZMod q)⁻¹, ?_⟩
    rw [← pow_two, this]

private lemma even_val_two {x y : ℤ} {m : ℕ}
    (hm : (m : ℤ) = x ^ 2 + x * y + y ^ 2) : Even (m.factorization 2) := by
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp
    by_cases hd : 2 ∣ m
    · have hpar : ∀ a b : ℤ, ¬ (2 : ℤ) ∣ a ^ 2 + a * b + b ^ 2 ∨ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b) := by
        intro a b
        have ha : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
        have hb : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · right
          exact ⟨Int.dvd_of_emod_eq_zero ha, Int.dvd_of_emod_eq_zero hb⟩
        · left
          intro h
          have : (a ^ 2 + a * b + b ^ 2) % 2 = 1 := by
            have := Int.add_emod (a ^ 2 + a * b) (b ^ 2) 2
            simp [Int.add_emod, Int.mul_emod, pow_two, ha, hb] at *
          have := Int.emod_eq_zero_of_dvd h
          omega
        · left
          intro h
          have := Int.emod_eq_zero_of_dvd h
          simp [Int.add_emod, Int.mul_emod, pow_two, ha, hb] at this
        · left
          intro h
          have := Int.emod_eq_zero_of_dvd h
          simp [Int.add_emod, Int.mul_emod, pow_two, ha, hb] at this
      have hdm : (2 : ℤ) ∣ (m : ℤ) := by exact_mod_cast hd
      rw [hm] at hdm
      rcases hpar x y with hno | ⟨hx, hy⟩
      · exact (hno hdm).elim
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      have hm4 : (m : ℤ) = 4 * (x' ^ 2 + x' * y' + y' ^ 2) := by rw [hm]; ring
      have hpos : 0 ≤ x' ^ 2 + x' * y' + y' ^ 2 := by
        nlinarith [sq_nonneg (2 * x' + y'), sq_nonneg y']
      let m' := (x' ^ 2 + x' * y' + y' ^ 2).toNat
      have hm' : (m' : ℤ) = x' ^ 2 + x' * y' + y' ^ 2 := Int.toNat_of_nonneg hpos
      have heq : m = 4 * m' := by
        have : (m : ℤ) = 4 * m' := by rw [hm4, ← hm']
        exact_mod_cast this
      have hm'0 : m' ≠ 0 := by
        intro h
        apply hm0
        rw [heq, h, mul_zero]
      have hlt : m' < m := by
        have : 0 < m' := Nat.pos_of_ne_zero hm'0
        omega
      have ih' := ih m' hlt hm'
      rw [heq, Nat.factorization_mul (by decide) hm'0, Finsupp.add_apply]
      have h4 : (4 : ℕ).factorization 2 = 2 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
        simp
      rw [h4]
      simpa [add_comm] using ih'.add even_two
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Even.zero

private lemma even_val_odd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hmod : q % 3 = 2)
    {x y : ℤ} {m : ℕ} (hm : (m : ℤ) = x ^ 2 + x * y + y ^ 2) :
    Even (m.factorization q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp
    by_cases hd : q ∣ m
    · have hdm : (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hd
      rw [hm] at hdm
      obtain ⟨hx, hy⟩ := dvd_both_of_dvd_form hq2 hmod hdm
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      have hm4 : (m : ℤ) = (q : ℤ) ^ 2 * (x' ^ 2 + x' * y' + y' ^ 2) := by rw [hm]; ring
      have hpos : 0 ≤ x' ^ 2 + x' * y' + y' ^ 2 := by
        nlinarith [sq_nonneg (2 * x' + y'), sq_nonneg y']
      let m' := (x' ^ 2 + x' * y' + y' ^ 2).toNat
      have hm' : (m' : ℤ) = x' ^ 2 + x' * y' + y' ^ 2 := Int.toNat_of_nonneg hpos
      have heq : m = q ^ 2 * m' := by
        have : (m : ℤ) = (q : ℤ) ^ 2 * m' := by rw [hm4, ← hm']
        exact_mod_cast this
      have hm'0 : m' ≠ 0 := by
        intro h
        apply hm0
        rw [heq, h, mul_zero]
      have hq1 : 1 < q := hq.one_lt
      have hlt : m' < m := by
        have hm'pos : 0 < m' := Nat.pos_of_ne_zero hm'0
        have hq4 : 4 ≤ q ^ 2 := by nlinarith
        nlinarith
      have ih' := ih m' hlt hm'
      rw [heq, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hm'0, Finsupp.add_apply,
        Nat.Prime.factorization_pow hq]
      simp [hq.factorization_self]
      simpa [add_comm] using ih'.add even_two
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Even.zero

theorem OMA.solution : OMA.R_oeis_a007497_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro q hq hmod m x y hm
  by_cases hq2 : q = 2
  · subst hq2
    exact even_val_two hm
  · exact even_val_odd hq hq2 hmod hm
