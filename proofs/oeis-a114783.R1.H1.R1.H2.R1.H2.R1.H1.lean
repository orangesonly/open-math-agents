import OMAReductions.R_oeis_a114783_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a114783.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

private lemma finite_cases :
    ∀ c j r s t : ZMod 9, (c = 2 ∨ c = -2 ∨ c = 3 ∨ c = -3) →
      s^2 - 10*t^2 = 0 → j*s + 10*r*t = c → j*t + r*s = c →
      s = t ∨ ((c = 3 ∨ c = -3) ∧ 3 ∣ s.val ∧ 3 ∣ t.val) := by
  decide +kernel

private lemma dvd_three_of_val (x : ℤ) (h : 3 ∣ (x : ZMod 9).val) : (3 : ℤ) ∣ x := by
  have hx : x % 9 = ((x : ZMod 9).val : ℤ) := by
    rw [ZMod.val_intCast]
    norm_num
  omega

theorem OMA.solution : OMA.R_oeis_a114783_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k p j r s t c q hp hc hj hjb hrb hn hm hx hy
  have hc' : c = 2 ∨ c = -2 ∨ c = 3 ∨ c = -3 := by
    rcases hc with hc | hc
    · rcases (abs_eq (by norm_num : (0:ℤ) ≤ 2)).mp hc with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (abs_eq (by norm_num : (0:ℤ) ≤ 3)).mp hc with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have h10 : (10 : ZMod 9) = 1 := by decide
  have h9 : (9 : ZMod 9) = 0 := by decide
  have hm' : (s : ZMod 9)^2 - 10*(t : ZMod 9)^2 = 0 := by
    have := congrArg (fun z : ℤ => (z : ZMod 9)) hm
    push_cast at this
    rw [this, h9]
    ring
  have hx' : (j : ZMod 9)*(s : ZMod 9) + 10*(r : ZMod 9)*(t : ZMod 9) = (c : ZMod 9) := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod 9)) hx
  have hy' : (j : ZMod 9)*(t : ZMod 9) + (r : ZMod 9)*(s : ZMod 9) = (c : ZMod 9) := by
    have := congrArg (fun z : ℤ => (z : ZMod 9)) hy
    push_cast at this
    rw [this, h10, one_pow, mul_one]
  have hc9 : (c : ZMod 9) = 2 ∨ (c : ZMod 9) = -2 ∨ (c : ZMod 9) = 3 ∨ (c : ZMod 9) = -3 := by
    rcases hc' with h | h | h | h <;> rw [h] <;> norm_num
  rcases finite_cases (c : ZMod 9) (j : ZMod 9) (r : ZMod 9) (s : ZMod 9) (t : ZMod 9) hc9 hm' hx' hy' with h | ⟨h3, hs, ht⟩
  · left
    have hd : (9 : ℤ) ∣ s - t := by
      have : ((s - t : ℤ) : ZMod 9) = 0 := by push_cast; rw [h, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp this
    obtain ⟨u, hu⟩ := hd
    exact ⟨u, by omega⟩
  · right
    refine ⟨?_, dvd_three_of_val s hs, dvd_three_of_val t ht⟩
    rcases hc' with h | h | h | h <;> rw [h] at h3 ⊢
    · exfalso
      revert h3
      decide
    · exfalso
      revert h3
      decide
    · norm_num
    · norm_num
