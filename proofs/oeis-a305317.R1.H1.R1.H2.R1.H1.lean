import OMAReductions.R_oeis_a305317_R1_H1_R1_H2_R1

-- Step oeis-a305317.R1.H1.R1.H2.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

private lemma bound_aux (t d s : ℤ) (ht : 1 ≤ t) (hd : 1 ≤ d)
    (hds : d ≤ s) (hst : s ≤ 2 * t)
    (E : d ^ 2 + s ^ 2 + 4 * t ^ 2 - 6 * (d * s) * t = 0) :
    d * s ≤ t ∧ s + d ≤ d * s + 1 ∧ s - d + 1 ≤ d * s := by
  have hs : 1 ≤ s := by omega
  have hsq : d ^ 2 ≤ s ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hds) (show 0 ≤ s + d by omega)]
  have hposS : 1 ≤ s ^ 2 := by nlinarith
  have hF : 0 ≤ -d ^ 2 + (3 * d - 2) * s ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ d - 1 by omega) (sq_nonneg s)]
  have ident1 : (2 * t - s) * (2 * t + s - 3 * (d * s)) =
      -d ^ 2 + (3 * d - 2) * s ^ 2 := by
    linear_combination E
  have hstrict : s < 2 * t := by
    by_contra hn
    have heq : 2 * t - s = 0 := by omega
    rw [heq, zero_mul] at ident1
    by_cases hd1 : d = 1
    · subst d
      nlinarith
    · have hd2 : 2 ≤ d := by omega
      have h := mul_nonneg (show 0 ≤ d - 2 by omega) (sq_nonneg s)
      nlinarith
  have hmid : 3 * (d * s) ≤ 2 * t + s := by
    by_contra hn
    have hneg : 2 * t + s - 3 * (d * s) < 0 := by omega
    have := mul_neg_of_pos_of_neg (show 0 < 2 * t - s by omega) hneg
    omega
  clear ident1 hF hstrict
  have hp1 : 1 ≤ d * s := by
    nlinarith [mul_nonneg (show 0 ≤ d - 1 by omega) (show 0 ≤ s - 1 by omega)]
  have h2t : 0 < 2 * t - d * s := by linarith
  have hpd : d ≤ d * s := by
    nlinarith [mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ s - 1 by omega)]
  have hps : s ≤ d * s := by
    nlinarith [mul_nonneg (show 0 ≤ d - 1 by omega) (show 0 ≤ s by omega)]
  have hfp : 0 ≤ 2 * (d * s) ^ 2 - d ^ 2 - s ^ 2 := by
    have q1 : d ^ 2 ≤ (d * s) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hpd) (show 0 ≤ d * s + d by omega)]
    have q2 : s ^ 2 ≤ (d * s) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hps) (show 0 ≤ d * s + s by omega)]
    linarith
  have ident2 : 2 * (t - d * s) * (2 * t - d * s) =
      2 * (d * s) ^ 2 - d ^ 2 - s ^ 2 := by
    linear_combination E
  have hpt : d * s ≤ t := by
    by_contra hn
    have hneg : t - d * s < 0 := by omega
    have := mul_neg_of_neg_of_pos hneg h2t
    linarith
  refine ⟨hpt, ?_, ?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ d - 1 by omega) (show 0 ≤ s - 1 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ d - 1 by omega) (show 0 ≤ s + 1 by omega)]

theorem OMA.solution : OMA.R_oeis_a305317_R1_H1_R1_H2_R1.H1 := by
  intro t p a b ht hba hsum h1 h2
  have e1 : 2 * (a : ℤ) ^ 2 + 2 * (t : ℤ) ^ 2 = (3 * (t : ℤ) + 1) * p := by
    exact_mod_cast h1
  have e2 : 2 * (b : ℤ) ^ 2 + 2 * (t : ℤ) ^ 2 + p = 3 * (t : ℤ) * p := by
    exact_mod_cast h2
  have hp : (p : ℤ) = ((a : ℤ) - b) * ((a : ℤ) + b) := by
    nlinarith [e1, e2]
  have E : ((a : ℤ) - b) ^ 2 + ((a : ℤ) + b) ^ 2 + 4 * (t : ℤ) ^ 2 -
      6 * (((a : ℤ) - b) * ((a : ℤ) + b)) * t = 0 := by
    have hsum2 : 2 * (a : ℤ)^2 + 2 * (b : ℤ)^2 + 4 * (t : ℤ)^2 = 6 * (t : ℤ) * (p : ℤ) := by
      nlinarith [e1, e2]
    rw [hp] at hsum2
    linear_combination hsum2
  have h := bound_aux (t : ℤ) ((a : ℤ) - b) ((a : ℤ) + b)
    (by omega) (by omega) (by omega) (by omega) E
  rw [← hp] at h
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast h.1
  · have := h.2.1
    omega
  · have := h.2.2
    omega
