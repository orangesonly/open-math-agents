import OMAReductions.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H1_R1

-- Step OeisA233549.conjecture_3.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_OeisA233549_conjecture_3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  have hex : ∀ q : ℕ, ∃ r : ZMod q, q.Prime → q % 4 = 1 → r^2 = -1 := by
    intro q
    by_cases h : q.Prime ∧ q % 4 = 1
    · have : Fact q.Prime := ⟨h.1⟩
      obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr (by omega)
      exact ⟨r, fun _ _ => by rw [pow_two]; exact hr.symm⟩
    · exact ⟨0, fun h1 h2 => (h ⟨h1,h2⟩).elim⟩
  choose r hr using hex
  refine ⟨r, ?_⟩
  intro q hq h4
  have : Fact q.Prime := ⟨hq⟩
  have hrq := hr q hq h4
  refine ⟨hrq, ?_⟩
  intro u v hd
  have hz : ((u : ZMod q)*(v : ZMod q))^2 + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff ((u*v)^2+1) q).mpr hd
    push_cast at h
    exact h
  have hv : (v : ZMod q) ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hvd : ¬ q ∣ v := fun h => hv ((ZMod.natCast_eq_zero_iff v q).mpr h)
  refine ⟨hvd, ?_⟩
  have hfac : ((u : ZMod q)*(v : ZMod q) - r q) *
      ((u : ZMod q)*(v : ZMod q) + r q) = 0 := by
    linear_combination hz - hrq
  rcases mul_eq_zero.mp hfac with h | h
  · left
    have he : (u : ZMod q)*(v : ZMod q) = r q := sub_eq_zero.mp h
    calc
      (u : ZMod q) = ((u : ZMod q)*(v : ZMod q))*(v : ZMod q)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hv, mul_one]
      _ = r q * (v : ZMod q)⁻¹ := by rw [he]
  · right
    have he : (u : ZMod q)*(v : ZMod q) = -r q := eq_neg_of_add_eq_zero_left h
    calc
      (u : ZMod q) = ((u : ZMod q)*(v : ZMod q))*(v : ZMod q)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hv, mul_one]
      _ = -(r q * (v : ZMod q)⁻¹) := by rw [he, neg_mul]
