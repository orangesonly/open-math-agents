import OMAReductions.R_mo_470571_R1_H3_R1

namespace OMA.P_mo_470571_R1_H3_R1_H1

open OMA.S_mo_470571

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, _ => acc
  | fuel + 1, acc, b, e, m =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      powModAux fuel acc' ((b * b) % m) (e / 2) m

private lemma powModAux_eq : ∀ (fuel acc b e m : ℕ), e < 2 ^ fuel → acc < m →
    powModAux fuel acc b e m = (acc * b ^ e) % m
  | 0, acc, b, e, m, he, hacc => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux, Nat.mod_eq_of_lt hacc]
  | fuel + 1, acc, b, e, m, he, hacc => by
    have hm : 0 < m := by omega
    unfold powModAux
    by_cases he0 : e = 0
    · subst he0
      simp [Nat.mod_eq_of_lt hacc]
    · have hbeq : (e == 0) = false := beq_false_of_ne he0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have he2 : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      by_cases hodd : e % 2 = 1
      · have hodd_b : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hodd_b, ↓reduceIte]
        have hacc' : (acc * b) % m < m := Nat.mod_lt _ hm
        rw [powModAux_eq fuel ((acc * b) % m) ((b * b) % m) (e / 2) m he2 hacc']
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, mul_assoc]
        have hexp : b ^ e = b * (b * b) ^ (e / 2) := by
          have : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
            rw [← sq, ← pow_mul]
          rw [this, ← pow_succ']
          congr 1
          omega
        rw [hexp]
      · have hodd_b : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hodd_b, Bool.false_eq_true, ↓reduceIte]
        rw [powModAux_eq fuel acc ((b * b) % m) (e / 2) m he2 hacc]
        rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        have hexp : b ^ e = (b * b) ^ (e / 2) := by
          have : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
            rw [← sq, ← pow_mul]
          rw [this]
          congr 1
          omega
        rw [hexp]

private def checkOne (k : ℕ) : Bool :=
  let n := 2 * k
  let p := n ^ 4 + 1
  decide (2 * p + 1 ≤ powModAux 50 1 2 (n ^ 4) (p * p))

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => checkOne lo && checkRange (lo + 1) c

private lemma checkRange_sound : ∀ (c lo : ℕ), checkRange lo c = true →
    ∀ k, lo ≤ k → k < lo + c → checkOne k = true
  | 0, lo, _, k, hlo, hhi => by omega
  | c + 1, lo, h, k, hlo, hhi => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hk : k = lo
    · subst hk; exact h.1
    · exact checkRange_sound c (lo + 1) h.2 k (by omega) (by omega)

private lemma mod_sub_one {a m : ℕ} (hm : 0 < m) (hr : 1 ≤ a % m) :
    (a - 1) % m = a % m - 1 := by
  have hdiv : m * (a / m) + a % m = a := Nat.div_add_mod a m
  have hsub : a - 1 = m * (a / m) + (a % m - 1) := by omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt]
  have hlt : a % m < m := Nat.mod_lt a hm
  omega

private lemma checkOne_implies (k : ℕ) (hk1 : 501 ≤ k) (hk2 : k ≤ 2500)
    (hchk : checkOne k = true) :
    2 * ((2 * k) ^ 4 + 1) ≤ J ((2 * k) ^ 4 + 1) := by
  unfold checkOne at hchk
  simp only [decide_eq_true_eq] at hchk
  set n := 2 * k
  set p := n ^ 4 + 1
  have he : n ^ 4 < 2 ^ 50 := by
    have hn : n ≤ 5000 := by omega
    calc n ^ 4 ≤ 5000 ^ 4 := Nat.pow_le_pow_left hn 4
      _ < 2 ^ 50 := by decide
  have hm : 1 < p * p := by
    have hp : 2 ≤ p := by
      have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
      omega
    nlinarith
  rw [powModAux_eq 50 1 2 (n ^ 4) (p * p) he hm, one_mul] at hchk
  unfold J
  have hsub : p - 1 = n ^ 4 := Nat.add_sub_cancel (n ^ 4) 1
  rw [hsub, sq]
  have hr : 1 ≤ 2 ^ (n ^ 4) % (p * p) := by omega
  rw [mod_sub_one (by omega) hr]
  omega

private lemma chunk0 : checkRange 501 200 = true := by decide +kernel
private lemma chunk1 : checkRange 701 200 = true := by decide +kernel
private lemma chunk2 : checkRange 901 200 = true := by decide +kernel
private lemma chunk3 : checkRange 1101 200 = true := by decide +kernel
private lemma chunk4 : checkRange 1301 200 = true := by decide +kernel
private lemma chunk5 : checkRange 1501 200 = true := by decide +kernel
private lemma chunk6 : checkRange 1701 200 = true := by decide +kernel
private lemma chunk7 : checkRange 1901 200 = true := by decide +kernel
private lemma chunk8 : checkRange 2101 200 = true := by decide +kernel
private lemma chunk9 : checkRange 2301 200 = true := by decide +kernel

theorem main_proof : OMA.R_mo_470571_R1_H3_R1.H1 := by
  intro n hgt hle heven
  obtain ⟨k, rfl⟩ := heven
  have hk1 : 501 ≤ k := by omega
  have hk2 : k ≤ 2500 := by omega
  have h2k : k + k = 2 * k := by omega
  rw [h2k]
  apply checkOne_implies k hk1 hk2
  by_cases h0 : k < 701
  · exact checkRange_sound 200 501 chunk0 k (by omega) h0
  by_cases h1 : k < 901
  · exact checkRange_sound 200 701 chunk1 k (by omega) h1
  by_cases h2 : k < 1101
  · exact checkRange_sound 200 901 chunk2 k (by omega) h2
  by_cases h3 : k < 1301
  · exact checkRange_sound 200 1101 chunk3 k (by omega) h3
  by_cases h4 : k < 1501
  · exact checkRange_sound 200 1301 chunk4 k (by omega) h4
  by_cases h5 : k < 1701
  · exact checkRange_sound 200 1501 chunk5 k (by omega) h5
  by_cases h6 : k < 1901
  · exact checkRange_sound 200 1701 chunk6 k (by omega) h6
  by_cases h7 : k < 2101
  · exact checkRange_sound 200 1901 chunk7 k (by omega) h7
  by_cases h8 : k < 2301
  · exact checkRange_sound 200 2101 chunk8 k (by omega) h8
  · exact checkRange_sound 200 2301 chunk9 k (by omega) (by omega)

end OMA.P_mo_470571_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1.H1 :=
  OMA.P_mo_470571_R1_H3_R1_H1.main_proof
