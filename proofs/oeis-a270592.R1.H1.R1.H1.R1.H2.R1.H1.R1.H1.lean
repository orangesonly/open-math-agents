import OMAReductions.R_oeis_a270592_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Step oeis-a270592.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open OMA.S_oeis_a270592

namespace A270592H1

lemma prim_le_prod : ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n →
    (∀ r ∈ S, r.Prime) → prim n ≤ ∏ r ∈ S, r := by
  intro n
  induction n with
  | zero =>
    intro S hS _
    have : S = ∅ := Finset.card_eq_zero.mp hS
    subst this
    simp [prim]
  | succ n ih =>
    intro S hS hprime
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let x := S.max' hne
    have hx : x ∈ S := Finset.max'_mem S hne
    have hcard : (S.erase x).card = n := by
      rw [Finset.card_erase_of_mem hx, hS]
      rfl
    have hT := ih (S.erase x) hcard (fun r hr => hprime r (Finset.mem_of_mem_erase hr))
    have hnth : Nat.nth Nat.Prime n ≤ x := by
      by_contra h
      have hlt : x < Nat.nth Nat.Prime n := by omega
      have hsub : S ⊆ (Finset.range (Nat.nth Nat.Prime n)).filter Nat.Prime := by
        intro r hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hprime r hr⟩
        exact lt_of_le_of_lt (Finset.le_max' S r hr) hlt
      have hc := Finset.card_le_card hsub
      rw [← Nat.count_eq_card_filter_range,
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hc
      omega
    have hp : prim (n + 1) = prim n * Nat.nth Nat.Prime n := by
      simp [prim, Finset.prod_range_succ]
    rw [hp, ← Finset.prod_erase_mul S (fun r => r) hx]
    exact Nat.mul_le_mul hT hnth

end A270592H1

theorem OMA.solution : OMA.R_oeis_a270592_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n p q hg hsmall
  let S := (p + 1).primeFactors ∩ (q + 1).primeFactors
  let P := ∏ r ∈ S, r
  have hprime : ∀ r ∈ S, r.Prime := by
    intro r hr
    exact Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hr).1
  have hP : ∀ a : ℕ, a ≠ 0 → S ⊆ a.primeFactors → P ∣ a := by
    intro a ha hsub
    have hrad : P ∣ ∏ r ∈ a.primeFactors, r :=
      Finset.prod_dvd_prod_of_subset S a.primeFactors (fun r => r) hsub
    exact hrad.trans (Nat.prod_primeFactors_dvd a)
  have hp : P ∣ p + 1 := hP (p + 1) (by omega) Finset.inter_subset_left
  have hq : P ∣ q + 1 := hP (q + 1) (by omega) Finset.inter_subset_right
  have hd : P ∣ q - p := by
    have h := Nat.dvd_sub hq hp
    simpa using h
  have hlt : p < q := hg.1.2.2.1
  have hbound : prim n ≤ P := A270592H1.prim_le_prod n S hg.2 hprime
  have hPpos : 0 < P := Finset.prod_pos (fun r hr => (hprime r hr).pos)
  obtain ⟨t, ht⟩ := hd
  have ht1 : t = 1 := by
    by_cases h0 : t = 0
    · subst h0
      simp at ht
      omega
    · by_contra h1
      have h2 : 2 ≤ t := by omega
      have : P * 2 ≤ P * t := Nat.mul_le_mul_left P h2
      omega
  have heq : q - p = P := by simpa [ht1] using ht
  exact ⟨heq, heq ▸ hp⟩
