import OMAReductions.R_oeis_a386885_R1_H1_R1_H2_R1_H1_R1

-- Step oeis-a386885.R1.H1.R1.H2.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a386885_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f w D x h n
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := h n
    rw [pow_succ, Function.iterate_succ_apply', Finset.prod_range_succ]
    calc
      D ^ n * D * (f (f^[n] x)).natAbs
          = D ^ n * (D * (f (f^[n] x)).natAbs) := by ring
      _ ≤ D ^ n * (w (f^[n] x) * (f^[n] x).natAbs) := Nat.mul_le_mul_left _ hs
      _ = w (f^[n] x) * (D ^ n * (f^[n] x).natAbs) := by ring
      _ ≤ w (f^[n] x) * ((∏ i ∈ Finset.range n, w (f^[i] x)) * x.natAbs) :=
          Nat.mul_le_mul_left _ ih
      _ = (∏ i ∈ Finset.range n, w (f^[i] x)) * w (f^[n] x) * x.natAbs := by ring
