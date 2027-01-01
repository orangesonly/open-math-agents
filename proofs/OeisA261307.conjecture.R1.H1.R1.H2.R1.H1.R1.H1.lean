import OMAReductions.R_OeisA261307_conjecture_R1_H1_R1_H2_R1_H1_R1

-- Step OeisA261307.conjecture.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open OMA.R_OeisA261307_conjecture_R1
open OeisA261307

theorem OMA.solution : OMA.R_OeisA261307_conjecture_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro j hj ha hg
  have hnext : a (j + 1) = a j - 1 := by
    rw [positive_step j hj ha, hg]
  have hb : 7 * (j + 1 + a (j + 1)) + 6 = 7 * (j + a j) + 6 := by
    rw [hnext]
    have : 1 ≤ a j := ha
    omega
  rw [hb, hnext]
  let q := (7 * (j + a j) + 6).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hmod : a j % q ≠ 0 := by
    intro hz
    have hqa : q ∣ a j := Nat.dvd_of_mod_eq_zero hz
    have hqb : q ∣ 7 * (j + a j) + 6 := Nat.minFac_dvd _
    have hlin : 7 * (j + a j) + 6 = (7 * j + 6) + 7 * a j := by ring
    have hq7 : q ∣ 7 * j + 6 := by
      have : q ∣ (7 * j + 6) + 7 * a j := by rwa [← hlin]
      exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hqa 7)).2 this
    have : q ∣ Nat.gcd (a j) (7 * j + 6) := Nat.dvd_gcd hqa hq7
    rw [hg] at this
    exact hq.ne_one (Nat.dvd_one.mp this)
  have hsub : (a j - 1) % q + 1 = a j % q := by
    have hge : 1 ≤ a j % q := Nat.pos_of_ne_zero hmod
    have hdiv : a j = q * (a j / q) + a j % q := (Nat.div_add_mod (a j) q).symm
    have hrepr : a j - 1 = q * (a j / q) + (a j % q - 1) := by omega
    rw [hrepr, Nat.mul_add_mod]
    rw [Nat.mod_eq_of_lt (by
      have := Nat.mod_lt (a j) hq.pos
      omega)]
    omega
  simpa [q] using hsub
