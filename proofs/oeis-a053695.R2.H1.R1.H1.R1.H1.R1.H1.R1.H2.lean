import OMAReductions.R_oeis_a053695_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Step oeis-a053695.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a053695_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by

  intro a b w hw hgrid x hax hxb
  let y0 := w * (x / w + 1)
  have hdiv : x < w * (x / w + 1) := by
    have h := Nat.lt_mul_div_succ x hw
    exact h
  have hmod : x % w < w := Nat.mod_lt x hw
  have heq : w * (x / w) + x % w = x := Nat.div_add_mod x w
  have hupper : y0 ≤ x + w := by
    dsimp [y0]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  let y := min y0 b
  have hxy : x < y := lt_min hdiv hxb
  have hyb : y ≤ b := min_le_right _ _
  have hyw : y ≤ x + w := (min_le_left _ _).trans hupper
  have hcond : w ∣ y ∨ y = b := by
    by_cases h : y0 ≤ b
    · left
      have : y = y0 := min_eq_left h
      rw [this]
      exact dvd_mul_right w _
    · right
      exact min_eq_right (by omega)
  obtain ⟨p,q,hp,hq,hpy,hyq,hqp⟩ := hgrid y (by omega) hyb hcond
  by_cases hxp : x < p
  · exact ⟨p,hp,hxp,by omega⟩
  · exact ⟨q,hq,by omega,by omega⟩
