import OMAReductions.R_oeis_a291191_R1_H3_R1

-- Step oeis-a291191.R1.H3.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a291191_R1_H3_R1.H2 := by
  intro n a b r u v hn hr hua hvb hpa hpb
  have ea : 2 ∣ a + u := by
    rw [← Nat.mod_add_div a 2, ← Nat.mod_add_div u 2]
    omega
  have eb : 2 ∣ b + v := by
    rw [← Nat.mod_add_div b 2, ← Nat.mod_add_div v 2]
    omega
  have da : 2 ∣ a - u := by
    have := Nat.mod_eq_of_lt (show a % 2 < 2 by omega)
    omega
  have db : 2 ∣ b - v := by omega
  let x := (a + u) / 2
  let y := (a - u) / 2
  let z := (b + v) / 2
  let w := (b - v) / 2
  have hx : 2 * x = a + u := Nat.mul_div_cancel' ea
  have hy : 2 * y = a - u := Nat.mul_div_cancel' da
  have hz : 2 * z = b + v := Nat.mul_div_cancel' eb
  have hw : 2 * w = b - v := Nat.mul_div_cancel' db
  refine ⟨x, y, z, w, ?_, ?_, ?_⟩
  · have hxy : 2 * (x ^ 2 + y ^ 2) = a ^ 2 + u ^ 2 := by
      have hx2 : (2 * x) ^ 2 = (a + u) ^ 2 := by rw [hx]
      have hy2 : (2 * y) ^ 2 = (a - u) ^ 2 := by rw [hy]
      have hsum : (a + u) ^ 2 + (a - u) ^ 2 = 2 * (a ^ 2 + u ^ 2) := by
        zify [hua]
        ring
      nlinarith
    have hzw : 2 * (z ^ 2 + w ^ 2) = b ^ 2 + v ^ 2 := by
      have hz2 : (2 * z) ^ 2 = (b + v) ^ 2 := by rw [hz]
      have hw2 : (2 * w) ^ 2 = (b - v) ^ 2 := by rw [hw]
      have hsum : (b + v) ^ 2 + (b - v) ^ 2 = 2 * (b ^ 2 + v ^ 2) := by
        zify [hvb]
        ring
      nlinarith
    have : a ^ 2 + b ^ 2 + u ^ 2 + v ^ 2 = 2 * n := by omega
    omega
  · omega
  · omega
