import OMAReductions.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R2

-- Step OeisA234246.conjecture_3.R1.H2.R1.H1.R1.H4.R2.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_OeisA234246_conjecture_3_R1_H2_R1_H1_R1_H4_R2.H2 := by

  classical
  intro e S B w L hL hS hw hsum
  by_contra hno
  have hbad : ∀ n ∈ S, 0 < w n → n ∈ B ∨ e - n ∈ B := by
    intro n hn hp
    by_contra h
    push_neg at h
    exact hno ⟨n, hn, h.1, h.2, hp⟩
  let P := S.filter (fun n => 0 < w n)
  let P1 := P.filter (fun n => n ∈ B)
  let P2 := P.filter (fun n => n ∉ B)
  have c1 : P1.card ≤ B.card := by
    apply Finset.card_le_card
    intro n hn
    exact (Finset.mem_filter.mp hn).2
  have c2 : P2.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun n => e - n)
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hp := Finset.mem_filter.mp hn'.1
      exact (hbad n hp.1 hp.2).resolve_left hn'.2
    · intro x hx y hy hxy
      have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
      have := hS x hxS
      have := hS y hyS
      dsimp only at hxy
      omega
  have bound : ∀ T : Finset ℕ, T ⊆ S → T.card ≤ B.card →
      ∑ n ∈ T, w n ≤ (B.card : ℝ) * L := by
    intro T hT hc
    calc
      ∑ n ∈ T, w n ≤ ∑ n ∈ T, L := Finset.sum_le_sum (fun n hn => hw n (hT hn))
      _ = (T.card : ℝ) * L := by simp
      _ ≤ (B.card : ℝ) * L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hL
  have b1 := bound P1 (fun n hn => (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1) c1
  have b2 := bound P2 (fun n hn => (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1) c2
  have hsp : ∑ n ∈ P1, w n + ∑ n ∈ P2, w n = ∑ n ∈ P, w n :=
    Finset.sum_filter_add_sum_filter_not P (fun n => n ∈ B) w
  have hs : ∑ n ∈ P, w n + ∑ n ∈ S.filter (fun n => ¬ 0 < w n), w n = ∑ n ∈ S, w n :=
    Finset.sum_filter_add_sum_filter_not S (fun n => 0 < w n) w
  have hneg : ∑ n ∈ S.filter (fun n => ¬ 0 < w n), w n ≤ 0 := by
    apply Finset.sum_nonpos
    intro n hn
    exact le_of_not_gt (Finset.mem_filter.mp hn).2
  linarith
