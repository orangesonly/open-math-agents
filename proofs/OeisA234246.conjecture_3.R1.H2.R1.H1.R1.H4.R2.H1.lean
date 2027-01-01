import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R2

-- Step OeisA234246.conjecture_3.R1.H2.R1.H1.R1.H4.R2.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R2.H1 := by

  intro e
  refine ⟨((Finset.range (Nat.sqrt e + 1)) ×ˢ (Finset.range (Nat.log 2 e + 1))).image
    (fun z : ℕ × ℕ => z.1 ^ z.2), ?_, ?_⟩
  · calc
      _ ≤ ((Finset.range (Nat.sqrt e + 1)) ×ˢ (Finset.range (Nat.log 2 e + 1))).card :=
        Finset.card_image_le
      _ = _ := by simp
  · intro n hn hne hnp
    obtain ⟨k, hk, hk0, p, hpn, rfl, hp⟩ :=
      (isPrimePow_nat_iff_bounded_log n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst this
      exact hnp (by simpa using hp)
    have hps : p * p ≤ e := by
      have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      rw [pow_two] at this
      exact this.trans hn
    have hpS : p ≤ Nat.sqrt e := Nat.le_sqrt.mpr hps
    have hkl : k ≤ Nat.log 2 e := hk.trans (Nat.log_mono_right hn)
    exact Finset.mem_image.mpr ⟨(p,k), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩
