import OMAReductions.R_oeis_a300002_R2_H2_R1_H2_R1

-- Step oeis-a300002.R2.H2.R1.H2.R1.H3
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open Finset

theorem OMA.solution : OMA.R_oeis_a300002_R2_H2_R1_H2_R1.H3 := by
  classical
  unfold OMA.R_oeis_a300002_R2_H2_R1_H2_R1.H3
  intro a y M L hM hsec
  let P : ℕ → ℕ × ℕ → Prop := fun n t =>
    t ∈ ((range L) ×ˢ (range L)).filter (fun t =>
      let i := t.1
      let j := t.2
      i < j ∧ y < a j ∧ a j < a i ∧
      (a i-a j) ∣ (j-i)*(a j-y) ∧
      (j-i)*(a j-y) < (a i-a j)*(L-j)) ∧
    (t.2-t.1)*(a t.2-y) = (a t.1-a t.2)*(n-t.2) ∧ t.2 < n
  have hex : ∀ n, n ∈ (Ico M L).filter (fun n => ∃ S : Finset ℕ, S ⊆ range n ∧ ¬ S ⊆ range M ∧
      S.card = 2 ∧ (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) = (y : ℚ)) →
      ∃ t, P n t := by
    intro n hn
    obtain ⟨hnI, S, hSn, hSM, hScard, hSint⟩ := mem_filter.mp hn
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hScard
    have hu : u < n := mem_range.mp (hSn (by simp))
    have hv : v < n := mem_range.mp (hSn (by simp))
    have hnL : n < L := (mem_Ico.mp hnI).2
    have build : ∀ i j : ℕ, i < j → j < n →
        ({i,j} : Finset ℕ) = {u,v} → ∃ t, P n t := by
      intro i j hij hjn he
      have hjM : M ≤ j := by
        by_contra hlt
        have hlt' : j < M := Nat.lt_of_not_ge hlt
        apply hSM
        rw [← he]
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rw [mem_range]
        rcases hz with rfl | rfl <;> omega
      have hy : y < a j := hM j hjM
      have hint : (Lagrange.interpolate {i,j} (fun t => (t:ℚ)) (fun t => (a t:ℚ))).eval (n:ℚ) = (y:ℚ) := by
        rw [he]; exact hSint
      obtain ⟨hai, heq⟩ := hsec i j n hij hjn hy hint
      refine ⟨(i,j), ?_, heq, hjn⟩
      rw [mem_filter, mem_product, mem_range, mem_range]
      refine ⟨⟨by omega, by omega⟩, hij, hy, hai, ⟨n-j, heq⟩, ?_⟩
      rw [heq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rcases lt_or_gt_of_ne huv with h | h
    · exact build u v h hv rfl
    · exact build v u h hu (Finset.pair_comm v u)
  let f : ℕ → ℕ × ℕ := fun n =>
    if h : ∃ t, P n t then Classical.choose h else (0,0)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro n hn
    have h := hex n hn
    have hf : P n (f n) := by
      dsimp [f]
      rw [dif_pos h]
      exact Classical.choose_spec h
    exact hf.1
  · intro n hn m hm hfm
    have hfn : P n (f n) := by
      dsimp [f]
      rw [dif_pos (hex n hn)]
      exact Classical.choose_spec (hex n hn)
    have hfm' : P m (f m) := by
      dsimp [f]
      rw [dif_pos (hex m hm)]
      exact Classical.choose_spec (hex m hm)
    rw [← hfm] at hfm'
    have ht := (mem_filter.mp hfn.1).2
    have hpos : 0 < a (f n).1 - a (f n).2 := Nat.sub_pos_of_lt ht.2.2.1
    have he : (a (f n).1-a (f n).2)*(n-(f n).2) =
        (a (f n).1-a (f n).2)*(m-(f n).2) := hfn.2.1.symm.trans hfm'.2.1
    have := Nat.eq_of_mul_eq_mul_left hpos he
    have h1 := hfn.2.2
    have h2 := hfm'.2.2
    omega
