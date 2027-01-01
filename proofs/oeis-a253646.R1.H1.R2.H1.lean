import OMAReductions.R_oeis_a253646_R1_H1_R2

-- Step oeis-a253646.R1.H1.R2.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

private lemma digits_drop (m d : ℕ) (hm : 0 ∉ Nat.digits 10 m) :
    Nat.digits 10 (m / 10 ^ d) = (Nat.digits 10 m).drop d := by
  rw [Nat.self_div_pow_eq_ofDigits_drop d m (by decide)]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro l hl
    exact Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hl)
  · intro hne hlast
    apply hm
    exact List.mem_of_mem_drop (hlast ▸ List.getLast_mem hne)

theorem OMA.solution : OMA.R_oeis_a253646_R1_H1_R2.H1 := by
  intro m d hm
  have hdrop := digits_drop m d hm
  constructor
  · rw [hdrop]
    intro h
    exact hm (List.mem_of_mem_drop h)
  · intro hle hmod
    have hpos : m / 10 ^ d ≠ 0 := by
      have := Nat.div_pos hle (pow_pos (by decide : 0 < 10) d)
      omega
    have hhead : (Nat.digits 10 (m / 10 ^ d)).head! = m / 10 ^ d % 10 :=
      Nat.head!_digits (by decide)
    have hne : Nat.digits 10 (m / 10 ^ d) ≠ [] := by
      simpa [Nat.digits_eq_nil_iff_eq_zero] using hpos
    have hmem : m / 10 ^ d % 10 ∈ Nat.digits 10 (m / 10 ^ d) := by
      cases hL : Nat.digits 10 (m / 10 ^ d) with
      | nil => exact (hne hL).elim
      | cons a t =>
        rw [← hhead, hL]
        simp
    rw [hdrop] at hmem
    exact hm (hmod ▸ List.mem_of_mem_drop hmem)
