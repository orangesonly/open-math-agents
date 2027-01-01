import OMAReductions.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H1_R1

-- Step OeisA233549.conjecture_3.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n p hn hp ho
  dsimp only
  set x := (p+1)*(n-p).totient with hxdef
  intro hcube
  have hn2 := Nat.even_iff.mp hn
  have ho2 := Nat.odd_iff.mp ho
  have hpos : 0 < x := by
    rw [hxdef]
    exact Nat.mul_pos (Nat.succ_pos p) (Nat.totient_pos.mpr (by omega))
  have hx2 : 2 ∣ x := by
    rw [hxdef]
    exact dvd_mul_of_dvd_left (by omega : 2 ∣ p+1) _
  set q := (x^2+1).minFac with hqdef
  have hq : q.Prime := by rw [hqdef]; exact Nat.minFac_prime (by nlinarith)
  have hqd : q ∣ x^2+1 := Nat.minFac_dvd _
  have : Fact q.Prime := ⟨hq⟩
  have hz : (x : ZMod q)^2 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (x^2+1) q).mpr hqd
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have h3 : q % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hz
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hqd
    have hxx : 2 ∣ x^2 := dvd_pow hx2 (by decide)
    omega
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  have hq4 : q % 4 = 1 := by omega
  have hprod : 4*x ≤ (n+1)^2 := by
    have hle : x ≤ (p+1)*(n-p) := by
      rw [hxdef]
      exact Nat.mul_le_mul_left _ (Nat.totient_le _)
    have hsum : (p+1)+(n-p) = n+1 := by omega
    have hs : 4*((p+1)*(n-p)) ≤ ((p+1)+(n-p))^2 := by
      zify
      nlinarith [sq_nonneg (((p:ℤ)+1)-((n-p:ℕ):ℤ))]
    rw [hsum] at hs
    omega
  have hxle : x ≤ (n+1)^2/4 := by omega
  refine ⟨q,hq,hq4,?_,hqd⟩
  exact hcube.trans (Nat.add_le_add_right (Nat.pow_le_pow_left hxle 2) 1)
