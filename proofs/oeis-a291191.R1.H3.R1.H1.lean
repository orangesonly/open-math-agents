import OMAReductions.R_oeis_a291191_R1_H3_R1

-- Step oeis-a291191.R1.H3.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open Finset

theorem OMA.solution : OMA.R_oeis_a291191_R1_H3_R1.H1 := by
  intro a b r hab hr hfac htest
  obtain ⟨x, y, hxy⟩ := (Nat.eq_sq_add_sq_iff (n := r)).2 hfac
  have hr2 : r % 2 = 1 := Nat.odd_iff.mp hr
  have hab2 : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0) := by
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have h : (a + b) % 2 = 1 := Nat.odd_iff.mp hab
    rw [Nat.add_mod] at h
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · omega
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · omega
  have hsqmod : ∀ z : ℕ, z ^ 2 % 2 = z % 2 := by
    intro z
    rw [Nat.pow_mod]
    have : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases this with h | h <;> simp [h]
  have hxypar : (x % 2 = 0 ∧ y % 2 = 1) ∨ (x % 2 = 1 ∧ y % 2 = 0) := by
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have : r % 2 = 0 := by
        rw [hxy, Nat.add_mod, hsqmod, hsqmod, hx, hy]
      omega
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
    · have : r % 2 = 0 := by
        rw [hxy, Nat.add_mod, hsqmod, hsqmod, hx, hy]
      omega
  have hbound : ∀ j c : ℕ, j ^ 2 ≤ r → IsSquare (r - j ^ 2) →
      (c = a ∨ c = b) → j % 2 = c % 2 → j ≤ c := by
    intro j c hle hsq hc hpc
    by_contra hgt
    have hlt : c < j := Nat.lt_of_not_ge hgt
    have hmemc : c ∈ ({a, b} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]
      exact hc
    have hj : j ∈ Ioc c r.sqrt := by
      rw [mem_Ioc]
      refine ⟨hlt, (Nat.le_sqrt).2 ?_⟩
      simpa [pow_two] using hle
    exact htest c hmemc j hj hpc hsq
  have hxle : x ^ 2 ≤ r := by rw [hxy]; exact Nat.le_add_right _ _
  have hyle : y ^ 2 ≤ r := by rw [hxy]; exact Nat.le_add_left _ _
  have hsx : IsSquare (r - x ^ 2) := ⟨y, by
    have : r - x ^ 2 = y ^ 2 := by rw [hxy, Nat.add_sub_cancel_left]
    rw [this, pow_two]⟩
  have hsy : IsSquare (r - y ^ 2) := ⟨x, by
    have : r - y ^ 2 = x ^ 2 := by rw [hxy, Nat.add_sub_cancel_right]
    rw [this, pow_two]⟩
  rcases hxypar with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
  · rcases hab2 with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · refine ⟨x, y, hxy, ?_, ?_, ?_, ?_⟩
      · exact hbound x a hxle hsx (Or.inl rfl) (by omega)
      · exact hbound y b hyle hsy (Or.inr rfl) (by omega)
      · omega
      · omega
    · refine ⟨y, x, by rw [hxy, add_comm], ?_, ?_, ?_, ?_⟩
      · exact hbound y a hyle hsy (Or.inl rfl) (by omega)
      · exact hbound x b hxle hsx (Or.inr rfl) (by omega)
      · omega
      · omega
  · rcases hab2 with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · refine ⟨y, x, by rw [hxy, add_comm], ?_, ?_, ?_, ?_⟩
      · exact hbound y a hyle hsy (Or.inl rfl) (by omega)
      · exact hbound x b hxle hsx (Or.inr rfl) (by omega)
      · omega
      · omega
    · refine ⟨x, y, hxy, ?_, ?_, ?_, ?_⟩
      · exact hbound x a hxle hsx (Or.inl rfl) (by omega)
      · exact hbound y b hyle hsy (Or.inr rfl) (by omega)
      · omega
      · omega
