import OMAStatements.S_oeis_a265233_c2

-- Credit: @orangesonly
-- Based on the explicit formula and recurrence proved by Juntao Jin,
-- J. Integer Sequences 29 (2026), Article 26.5.3.

namespace OMA.S_oeis_a265233_c2

open Finset

def ch (n k : ℕ) : ℚ := (n.choose k : ℚ)

lemma ch_zero_of_lt {n k : ℕ} (h : n < k) : ch n k = 0 := by
  simp [ch, Nat.choose_eq_zero_of_lt h]

@[simp] lemma ch_zero (n : ℕ) : ch n 0 = 1 := by simp [ch]

lemma ch_down (n k : ℕ) :
    ((n : ℚ) + 1) * ch n k = ((n : ℚ) + 1 - k) * ch (n + 1) k := by
  by_cases h : k ≤ n + 1
  · have H := Nat.choose_mul_succ_eq n k
    have H' : (n.choose k : ℚ) * ((n : ℚ) + 1) =
        ((n + 1).choose k : ℚ) * (((n + 1 - k : ℕ) : ℚ)) := by exact_mod_cast H
    rw [Nat.cast_sub h] at H'
    push_cast at H'
    dsimp [ch]
    linear_combination H'
  · have h1 : n < k := by omega
    have h2 : n + 1 < k := by omega
    simp [ch_zero_of_lt h1, ch_zero_of_lt h2]

lemma ch_right (n k : ℕ) :
    ((k : ℚ) + 1) * ch n (k + 1) = ((n : ℚ) - k) * ch n k := by
  by_cases h : k ≤ n
  · have H := Nat.choose_succ_right_eq n k
    have H' : (n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) =
        (n.choose k : ℚ) * (((n - k : ℕ) : ℚ)) := by exact_mod_cast H
    rw [Nat.cast_sub h] at H'
    dsimp [ch]
    linear_combination H'
  · have h1 : n < k := by omega
    have h2 : n < k + 1 := by omega
    simp [ch_zero_of_lt h1, ch_zero_of_lt h2]

lemma ch_up (n k : ℕ) :
    ((k : ℚ) + 1) * ch (n + 1) (k + 1) = ((n : ℚ) + 1) * ch n k := by
  have H := Nat.add_one_mul_choose_eq n k
  have H' : ((n : ℚ)+1) * (n.choose k : ℚ) =
      ((n+1).choose (k+1) : ℚ) * ((k:ℚ)+1) := by exact_mod_cast H
  dsimp [ch]
  linear_combination -H'

def fr (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), ch n k ^ 3

lemma fr_extend (n N : ℕ) (h : n ≤ N) :
    fr n = ∑ k ∈ range (N + 1), ch n k ^ 3 := by
  unfold fr
  apply Finset.sum_subset
  · intro k hk
    simp only [mem_range] at *
    omega
  · intro k hk hn
    simp only [mem_range] at *
    simp [ch_zero_of_lt (show n < k by omega)]

def cert (n k : ℕ) : ℚ :=
  4 * (k : ℚ) ^ 3 - 18 * (k : ℚ) ^ 2 * n - 30 * (k : ℚ) ^ 2 +
  27 * (k : ℚ) * n ^ 2 + 93 * (k : ℚ) * n + 78 * (k : ℚ) -
  14 * (n : ℚ) ^ 3 - 74 * (n : ℚ) ^ 2 - 128 * n - 72

def gg (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => cert n (k + 1) * ch (n + 1) k ^ 3

lemma fr_term (n k : ℕ) :
    ((n : ℚ) + 1) *
      (((n : ℚ) + 2) ^ 2 * ch (n + 2) k ^ 3 -
       (7 * ((n : ℚ) + 2) ^ 2 - 7 * ((n : ℚ) + 2) + 2) * ch (n + 1) k ^ 3 -
       8 * ((n : ℚ) + 1) ^ 2 * ch n k ^ 3) =
    gg n (k + 1) - gg n k := by
  cases k with
  | zero =>
    simp [gg, cert]
    ring
  | succ k =>
    have hB := ch_up (n + 1) k
    have hA := ch_right (n + 1) k
    have hD := ch_down n (k + 1)
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have eB : ch (n + 2) (k + 1) = ((n : ℚ) + 2) * ch (n + 1) k / ((k : ℚ) + 1) := by
      apply (eq_div_iff hk).2
      push_cast at hB
      nlinarith [hB]
    have eA : ch (n + 1) (k + 1) = ((n : ℚ) + 1 - k) * ch (n + 1) k / ((k : ℚ) + 1) := by
      apply (eq_div_iff hk).2
      push_cast at hA
      nlinarith [hA]
    have eD : ch n (k + 1) = ((n : ℚ) - k) * ch (n + 1) (k + 1) / ((n : ℚ) + 1) := by
      apply (eq_div_iff hn).2
      push_cast at hD
      nlinarith [hD]
    simp only [gg]
    rw [eB, eD, eA]
    simp only [cert]
    push_cast
    field_simp
    ring

lemma fr_rec (n : ℕ) :
    ((n : ℚ) + 2) ^ 2 * fr (n + 2) -
      (7 * ((n : ℚ) + 2) ^ 2 - 7 * ((n : ℚ) + 2) + 2) * fr (n + 1) -
      8 * ((n : ℚ) + 1) ^ 2 * fr n = 0 := by
  let L := ((n : ℚ) + 2) ^ 2 * fr (n + 2) -
      (7 * ((n : ℚ) + 2) ^ 2 - 7 * ((n : ℚ) + 2) + 2) * fr (n + 1) -
      8 * ((n : ℚ) + 1) ^ 2 * fr n
  have hs : ((n : ℚ) + 1) * L =
      ∑ k ∈ range (n + 3), (gg n (k + 1) - gg n k) := by
    dsimp [L]
    rw [fr_extend (n + 2) (n + 2) (by omega),
        fr_extend (n + 1) (n + 2) (by omega),
        fr_extend n (n + 2) (by omega)]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    exact fr_term n k
  rw [Finset.sum_range_sub] at hs
  have hend : gg n (n + 3) = 0 := by
    change cert n (n + 2 + 1) * ch (n + 1) (n + 2) ^ 3 = 0
    rw [ch_zero_of_lt (by omega)]
    ring
  rw [hend] at hs
  simp only [gg] at hs
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  change L = 0
  exact (mul_eq_zero.mp (by simpa using hs)).resolve_left hn

def W (n m : ℕ) : ℚ := ch n m * 4 ^ (n - m)

def bb (n : ℕ) : ℚ := ∑ m ∈ range (n + 1), W n m * fr m

lemma W_zero {n m : ℕ} (h : n < m) : W n m = 0 := by
  simp [W, ch_zero_of_lt h]

lemma bb_extend (n N : ℕ) (h : n ≤ N) :
    bb n = ∑ m ∈ range (N + 1), W n m * fr m := by
  unfold bb
  apply Finset.sum_subset
  · intro k hk
    simp only [mem_range] at *
    omega
  · intro k hk hn
    simp only [mem_range] at *
    simp [W_zero (show n < k by omega)]

lemma W_down (n m : ℕ) :
    4 * ((n : ℚ) + 1) * W n m = ((n : ℚ) + 1 - m) * W (n + 1) m := by
  by_cases h : m ≤ n
  · have e : n + 1 - m = (n - m) + 1 := by omega
    unfold W
    rw [e, pow_succ]
    have H := ch_down n m
    linear_combination (4 * (4 : ℚ) ^ (n - m)) * H
  · by_cases h2 : m = n + 1
    · subst m
      simp [W_zero (show n < n + 1 by omega)]
    · have h1 : n < m := by omega
      have h3 : n + 1 < m := by omega
      simp [W_zero h1, W_zero h3]

lemma W_right (n m : ℕ) :
    4 * ((m : ℚ) + 1) * W n (m + 1) = ((n : ℚ) - m) * W n m := by
  by_cases h : m < n
  · have e : n - m = (n - (m + 1)) + 1 := by omega
    unfold W
    rw [e, pow_succ]
    have H := ch_right n m
    linear_combination (4 * (4 : ℚ) ^ (n - (m + 1))) * H
  · by_cases h2 : m = n
    · subst m
      simp [W_zero (show n < n + 1 by omega)]
    · have h1 : n < m := by omega
      have h3 : n < m + 1 := by omega
      simp [W_zero h1, W_zero h3]

def fe (m : ℕ) : ℚ → ℚ := fun x => x

def franelExpr : ℕ → ℚ
  | 0 => 0
  | 1 => fr 1 - 2 * fr 0
  | n + 2 =>
      ((n : ℚ) + 2) ^ 2 * fr (n + 2) -
       (7 * ((n : ℚ) + 2) ^ 2 - 7 * ((n : ℚ) + 2) + 2) * fr (n + 1) -
       8 * ((n : ℚ) + 1) ^ 2 * fr n

lemma franelExpr_zero (n : ℕ) : franelExpr n = 0 := by
  match n with
  | 0 => rfl
  | 1 => norm_num [franelExpr, fr, ch, Finset.sum_range_succ]
  | n + 2 => exact fr_rec n

def cw (N m : ℕ) : ℚ := (m : ℚ) * W N m

def vv (N : ℕ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => cw N (m + 1) * (7 * ((m : ℚ) + 1) ^ 2 - 7 * ((m : ℚ) + 1) + 2) * fr m

def ww (N : ℕ) : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | m + 2 => cw N (m + 2) * (8 * ((m : ℚ) + 1) ^ 2) * fr m

lemma combined_zero (N m : ℕ) :
    cw N m * (m : ℚ) ^ 2 * fr m - vv N m - ww N m = 0 := by
  have hz := franelExpr_zero m
  have H : cw N m * (m : ℚ) ^ 2 * fr m - vv N m - ww N m =
      cw N m * franelExpr m := by
    match m with
    | 0 => simp [vv, ww, franelExpr]
    | 1 => simp [vv, ww, franelExpr]; ring
    | m + 2 =>
      simp only [vv, ww, franelExpr]
      push_cast
      ring
  rw [H, hz, mul_zero]

lemma shift_sum (f : ℕ → ℚ) (M : ℕ) (h0 : f 0 = 0) (hM : f M = 0) :
    ∑ m ∈ range M, f (m + 1) = ∑ m ∈ range M, f m := by
  have h1 := Finset.sum_range_succ' f M
  have h2 := Finset.sum_range_succ f M
  rw [h0, add_zero] at h1
  rw [hM, add_zero] at h2
  exact h1.symm.trans h2

lemma cw_zero {N m : ℕ} (h : N < m) : cw N m = 0 := by
  simp [cw, W_zero h]

lemma transform_zero (N : ℕ) :
    ∑ m ∈ range (N + 3),
      (cw N m * (m : ℚ) ^ 2 -
       cw N (m + 1) * (7 * ((m : ℚ) + 1) ^ 2 - 7 * ((m : ℚ) + 1) + 2) -
       cw N (m + 2) * (8 * ((m : ℚ) + 1) ^ 2)) * fr m = 0 := by
  have hv : ∑ m ∈ range (N + 3), vv N (m + 1) = ∑ m ∈ range (N + 3), vv N m := by
    apply shift_sum
    · rfl
    · change cw N (N + 2 + 1) * _ * _ = 0
      rw [cw_zero (by omega)]
      ring
  have hw : ∑ m ∈ range (N + 3), ww N (m + 2) = ∑ m ∈ range (N + 3), ww N m := by
    have h1 : ∑ m ∈ range (N + 3), ww N (m + 1) = ∑ m ∈ range (N + 3), ww N m := by
      apply shift_sum
      · rfl
      · change cw N (N + 1 + 2) * _ * _ = 0
        rw [cw_zero (by omega)]
        ring
    have h2 : ∑ m ∈ range (N + 3), ww N (m + 1 + 1) =
        ∑ m ∈ range (N + 3), ww N (m + 1) := by
      apply shift_sum (fun m => ww N (m + 1))
      · rfl
      · change cw N (N + 2 + 2) * _ * _ = 0
        rw [cw_zero (by omega)]
        ring
    exact h2.trans h1
  calc
    _ = (∑ m ∈ range (N + 3), cw N m * (m : ℚ) ^ 2 * fr m) -
        (∑ m ∈ range (N + 3), vv N (m + 1)) -
        (∑ m ∈ range (N + 3), ww N (m + 2)) := by
          simp only [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro m hm
          simp only [vv, ww]
          ring
    _ = ∑ m ∈ range (N + 3), (cw N m * (m : ℚ) ^ 2 * fr m - vv N m - ww N m) := by
          rw [hv, hw]
          simp only [Finset.sum_sub_distrib]
    _ = 0 := by simp [combined_zero]

lemma transform_coeff (n m : ℕ) :
    ((n : ℚ) + 3) *
      (((n : ℚ) + 3) ^ 2 * W (n + 3) m +
       (-19 * ((n : ℚ) + 3) ^ 2 + 19 * ((n : ℚ) + 3) - 6) * W (n + 2) m +
       96 * ((n : ℚ) + 2) ^ 2 * W (n + 1) m -
       144 * ((n : ℚ) + 2) * ((n : ℚ) + 1) * W n m) =
    cw (n + 3) m * (m : ℚ) ^ 2 -
       cw (n + 3) (m + 1) * (7 * ((m : ℚ) + 1) ^ 2 - 7 * ((m : ℚ) + 1) + 2) -
       cw (n + 3) (m + 2) * (8 * ((m : ℚ) + 1) ^ 2) := by
  have d2 := W_down (n + 2) m
  have d1 := W_down (n + 1) m
  have d0 := W_down n m
  have r0 := W_right (n + 3) m
  have r1 := W_right (n + 3) (m + 1)
  push_cast at d2 d1 d0 r0 r1
  have e2 : W (n + 2) m =
      ((n : ℚ) + 3 - m) * W (n + 3) m / (4 * ((n : ℚ) + 3)) := by
    apply (eq_div_iff (by positivity)).2
    linear_combination d2
  have e1 : W (n + 1) m =
      ((n : ℚ) + 2 - m) * W (n + 2) m / (4 * ((n : ℚ) + 2)) := by
    apply (eq_div_iff (by positivity)).2
    linear_combination d1
  have e0 : W n m =
      ((n : ℚ) + 1 - m) * W (n + 1) m / (4 * ((n : ℚ) + 1)) := by
    apply (eq_div_iff (by positivity)).2
    linear_combination d0
  have f1 : W (n + 3) (m + 1) =
      ((n : ℚ) + 3 - m) * W (n + 3) m / (4 * ((m : ℚ) + 1)) := by
    apply (eq_div_iff (by positivity)).2
    linear_combination r0
  have f2 : W (n + 3) (m + 2) =
      ((n : ℚ) + 3 - ((m : ℚ) + 1)) * W (n + 3) (m + 1) /
        (4 * ((m : ℚ) + 2)) := by
    apply (eq_div_iff (by positivity)).2
    linear_combination r1
  unfold cw
  rw [e0, e1, e2, show m + 2 = m + 1 + 1 by omega]
  rw [← show m + 2 = m + 1 + 1 by omega, f2, f1]
  push_cast
  field_simp
  ring

lemma bb_rec (n : ℕ) :
    ((n : ℚ) + 3) ^ 2 * bb (n + 3) +
      (-19 * ((n : ℚ) + 3) ^ 2 + 19 * ((n : ℚ) + 3) - 6) * bb (n + 2) +
      96 * ((n : ℚ) + 2) ^ 2 * bb (n + 1) -
      144 * ((n : ℚ) + 2) * ((n : ℚ) + 1) * bb n = 0 := by
  let L := ((n : ℚ) + 3) ^ 2 * bb (n + 3) +
      (-19 * ((n : ℚ) + 3) ^ 2 + 19 * ((n : ℚ) + 3) - 6) * bb (n + 2) +
      96 * ((n : ℚ) + 2) ^ 2 * bb (n + 1) -
      144 * ((n : ℚ) + 2) * ((n : ℚ) + 1) * bb n
  have H : ((n : ℚ) + 3) * L = 0 := by
    rw [← transform_zero (n + 3)]
    dsimp [L]
    rw [bb_extend (n + 3) (n + 5) (by omega),
        bb_extend (n + 2) (n + 5) (by omega),
        bb_extend (n + 1) (n + 5) (by omega),
        bb_extend n (n + 5) (by omega)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    have C := transform_coeff n m
    linear_combination (fr m) * C
  exact (mul_eq_zero.mp H).resolve_left (by positivity)

abbrev MP := MvPolynomial (Fin 3) ℚ

def cnt {n : ℕ} (A : Fin 3 → Fin n → Fin 3) (v : Fin 3) : ℕ :=
  (Finset.univ.filter fun p : Fin 3 × Fin n => A p.1 p.2 = v).card

noncomputable def dg (n : ℕ) : Fin 3 →₀ ℕ := ∑ v : Fin 3, Finsupp.single v n

@[simp] lemma dg_apply (n : ℕ) (v : Fin 3) : dg n v = n := by
  classical
  simp [dg, Finsupp.single_apply]

noncomputable def ex {n : ℕ} (A : Fin 3 → Fin n → Fin 3) : Fin 3 →₀ ℕ :=
  ∑ p : Fin 3 × Fin n, Finsupp.single (A p.1 p.2) 1

lemma ex_apply {n : ℕ} (A : Fin 3 → Fin n → Fin 3) (v : Fin 3) :
    ex A v = cnt A v := by
  classical
  simp [ex, cnt, Finsupp.single_apply, Finset.sum_boole]

noncomputable def wt {n : ℕ} (A : Fin 3 → Fin n → Fin 3) : MP :=
  ∏ j : Fin n, ∏ r : Fin 3, MvPolynomial.X (A r j)

lemma X_monomial (v : Fin 3) :
    (MvPolynomial.X v : MP) = MvPolynomial.monomial (Finsupp.single v 1) 1 := by
  simpa using (MvPolynomial.X_pow_eq_monomial (R := ℚ) (n := v) (e := 1))

lemma wt_eq {n : ℕ} (A : Fin 3 → Fin n → Fin 3) :
    wt A = MvPolynomial.monomial (ex A) 1 := by
  unfold wt ex
  rw [MvPolynomial.monomial_sum_index, map_one, one_mul]
  simp only [← X_monomial]
  rw [Fintype.prod_prod_type]
  exact Finset.prod_comm

lemma wt_coeff {n : ℕ} (A : Fin 3 → Fin n → Fin 3) :
    (wt A).coeff (dg n) = if ∀ v : Fin 3, cnt A v = n then 1 else 0 := by
  classical
  rw [wt_eq, MvPolynomial.coeff_monomial]
  congr 1
  apply propext
  constructor
  · intro h v
    have := DFunLike.congr_fun h v
    simpa [ex_apply] using this
  · intro h
    ext v
    simp [ex_apply, h v]

def Vert {n : ℕ} (A : Fin 3 → Fin n → Fin 3) : Prop :=
  ∀ j : Fin n, A 0 j ≠ A 1 j ∧ A 1 j ≠ A 2 j

instance {n : ℕ} : DecidablePred (@Vert n) := fun A => by
  unfold Vert
  infer_instance

noncomputable def colPoly : MP :=
  ∑ c : Fin 3 → Fin 3,
    if c 0 ≠ c 1 ∧ c 1 ≠ c 2 then ∏ r : Fin 3, (MvPolynomial.X (c r) : MP) else 0

def trans (n : ℕ) : (Fin 3 → Fin n → Fin 3) ≃ (Fin n → Fin 3 → Fin 3) where
  toFun A j r := A r j
  invFun B r j := B j r
  left_inv A := rfl
  right_inv B := rfl

lemma colPoly_pow (n : ℕ) :
    colPoly ^ n =
      ∑ A : Fin 3 → Fin n → Fin 3, if Vert A then wt A else 0 := by
  classical
  unfold colPoly
  rw [Fintype.sum_pow]
  apply Fintype.sum_equiv (trans n).symm
  intro B
  by_cases h : ∀ j : Fin n, B j 0 ≠ B j 1 ∧ B j 1 ≠ B j 2
  · have hv : Vert ((trans n).symm B) := h
    simp only [hv, ↓reduceIte]
    apply Finset.prod_congr rfl
    intro j hj
    simp [h j, trans]
  · have hv : ¬ Vert ((trans n).symm B) := h
    simp only [hv, ↓reduceIte]
    push Not at h
    obtain ⟨j, hj⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [if_neg]
    intro hh
    by_cases h01 : B j 0 = B j 1
    · exact hh.1 h01
    · exact hh.2 (hj h01)

def Raw {n : ℕ} (A : Fin 3 → Fin n → Fin 3) : Prop :=
  (∀ v : Fin 3, cnt A v = n) ∧ Vert A

instance {n : ℕ} : DecidablePred (@Raw n) := fun A => by
  unfold Raw
  infer_instance

def rawCount (n : ℕ) : ℕ := Fintype.card {A : Fin 3 → Fin n → Fin 3 // Raw A}

lemma rawCount_coeff (n : ℕ) :
    (rawCount n : ℚ) = (colPoly ^ n).coeff (dg n) := by
  classical
  rw [colPoly_pow, MvPolynomial.coeff_sum]
  unfold rawCount
  rw [Fintype.card_subtype]
  simp only [Finset.card_eq_sum_ones]
  rw [Finset.sum_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro A hA
  by_cases hv : Vert A <;> by_cases hc : ∀ v : Fin 3, cnt A v = n <;>
    simp [Raw, hv, hc, wt_coeff]

noncomputable def xp (v : Fin 3) : MP := MvPolynomial.X v

lemma xp_pow (v : Fin 3) (k : ℕ) :
    xp v ^ k = MvPolynomial.monomial (Finsupp.single v k) 1 :=
  MvPolynomial.X_pow_eq_monomial

noncomputable def mono3 (i j k : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

lemma xp_product (i j k : ℕ) :
    xp 0 ^ i * xp 1 ^ j * xp 2 ^ k =
      MvPolynomial.monomial (mono3 i j k) (1 : ℚ) := by
  simp [xp_pow, mono3, MvPolynomial.monomial_mul]

lemma mono3_eq_dg (i j k n : ℕ) :
    mono3 i j k = dg n ↔ i = n ∧ j = n ∧ k = n := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    have h2 := DFunLike.congr_fun h 2
    simpa [mono3, Finsupp.single_apply] using And.intro h0 (And.intro h1 h2)
  · rintro ⟨rfl, rfl, rfl⟩
    simp [mono3, dg, Fin.sum_univ_three]

lemma colPoly_decomp :
    colPoly =
      (xp 0 + xp 1) * (xp 1 + xp 2) * (xp 2 + xp 0) +
      4 * (xp 0 * xp 1 * xp 2) := by
  have he : ∀ F : (Fin 3 → Fin 3) → MP,
      ∑ c, F c = ∑ x : Fin 3, ∑ y : Fin 3, ∑ z : Fin 3, F ![x,y,z] := by
    intro F
    let E : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 → Fin 3) :=
      { toFun := fun t => ![t.1,t.2.1,t.2.2]
        invFun := fun c => (c 0,c 1,c 2)
        left_inv := by intro t; rfl
        right_inv := by intro c; funext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv E (fun t => F (E t)) F (by intro t; rfl)]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Fintype.sum_prod_type]
    rfl
  unfold colPoly
  rw [he]
  simp [Fin.sum_univ_three, Fin.prod_univ_three, xp]
  ring


lemma coeff_scaled_mono (d e : Fin 3 →₀ ℕ) (q : ℚ) :
    (MvPolynomial.C q * MvPolynomial.monomial d (1 : ℚ)).coeff e =
      if d = e then q else 0 := by
  simp [MvPolynomial.coeff_C_mul]

lemma triple_sum {R : Type*} [CommSemiring R] (s t u : Finset ℕ)
    (A B C : ℕ → R) :
    (∑ i ∈ s, A i) * (∑ j ∈ t, B j) * (∑ k ∈ u, C k) =
      ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, A i * B j * C k := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]

lemma coeff_fr (m : ℕ) :
    (((xp 0 + xp 1) * (xp 1 + xp 2) * (xp 2 + xp 0)) ^ m).coeff (dg m) = fr m := by
  classical
  have expand :
      ((xp 0 + xp 1) * (xp 1 + xp 2) * (xp 2 + xp 0)) ^ m =
      ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1),
        (xp 0 ^ i * xp 1 ^ (m - i) * (m.choose i : MP)) *
        (xp 1 ^ j * xp 2 ^ (m - j) * (m.choose j : MP)) *
        (xp 2 ^ k * xp 0 ^ (m - k) * (m.choose k : MP)) := by
    rw [mul_pow, mul_pow, add_pow, add_pow, add_pow]
    exact triple_sum _ _ _ _ _ _
  rw [expand]
  have term : ∀ i j k : ℕ,
      (xp 0 ^ i * xp 1 ^ (m - i) * (m.choose i : MP)) *
        (xp 1 ^ j * xp 2 ^ (m - j) * (m.choose j : MP)) *
        (xp 2 ^ k * xp 0 ^ (m - k) * (m.choose k : MP)) =
      MvPolynomial.C (ch m i * ch m j * ch m k) *
        MvPolynomial.monomial
          (mono3 (i + (m - k)) ((m - i) + j) ((m - j) + k)) (1 : ℚ) := by
    intro i j k
    rw [← xp_product]
    simp only [map_mul, ch, map_natCast, pow_add]
    ring
  simp only [term, MvPolynomial.coeff_sum, coeff_scaled_mono, mono3_eq_dg]
  unfold fr
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · have him : i ≤ m := by simpa only [mem_range, Nat.lt_succ_iff] using hi
      have hh : i + (m - i) = m ∧ m - i + i = m ∧ m - i + i = m := by omega
      simp only [hh]
      simp
      ring
    · intro k hk hki
      rw [if_neg]
      intro h
      have hkm : k ≤ m := by simpa only [mem_range, Nat.lt_succ_iff] using hk
      omega
    · intro h
      exact (h hi).elim
  · intro j hj hji
    apply Finset.sum_eq_zero
    intro k hk
    rw [if_neg]
    intro h
    have him : i ≤ m := by simpa only [mem_range, Nat.lt_succ_iff] using hi
    omega
  · intro h
    exact (h hi).elim

lemma xyz_pow (t : ℕ) :
    (xp 0 * xp 1 * xp 2) ^ t =
      MvPolynomial.monomial (dg t) (1 : ℚ) := by
  rw [mul_pow, mul_pow, xp_product]
  rw [(mono3_eq_dg t t t t).2 ⟨rfl,rfl,rfl⟩]

lemma dg_add (a b : ℕ) : dg a + dg b = dg (a + b) := by
  ext v
  simp

lemma rawCount_formula (n : ℕ) : (rawCount n : ℚ) = bb n := by
  classical
  rw [rawCount_coeff, colPoly_decomp, add_pow, MvPolynomial.coeff_sum]
  unfold bb
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hm
  let U := ((xp 0 + xp 1) * (xp 1 + xp 2) * (xp 2 + xp 0)) ^ m
  have he :
      U * (4 * (xp 0 * xp 1 * xp 2)) ^ (n - m) * (n.choose m : MP) =
      MvPolynomial.monomial (dg (n - m)) (1 : ℚ) *
        (MvPolynomial.C (W n m) * U) := by
    rw [← xyz_pow]
    simp only [mul_pow, W, ch, map_mul, map_pow, map_natCast, map_ofNat]
    ring
  change (U * (4 * (xp 0 * xp 1 * xp 2)) ^ (n - m) * (n.choose m : MP)).coeff (dg n) = _
  rw [he]
  have hd : dg n = dg (n - m) + dg m := by
    rw [dg_add, Nat.sub_add_cancel hmn]
  rw [hd, MvPolynomial.coeff_monomial_mul, one_mul, MvPolynomial.coeff_C_mul]
  rw [coeff_fr]

abbrev Arr (n : ℕ) := Fin 3 → Fin n → Fin 3

def pos {n : ℕ} (p : Fin 3 × Fin n) : ℕ := p.1.val * n + p.2.val

def Canon {n : ℕ} (A : Arr n) : Prop :=
  ∀ (r : Fin 3) (j : Fin n), (A r j : ℕ) ≤
    (Finset.univ.filter fun p : Fin 3 × Fin n =>
      pos p < pos (r,j)).sup fun p => (A p.1 p.2 : ℕ) + 1

lemma canon_iff {n : ℕ} (A : Arr n) :
    Canon A ↔ ∀ p : Fin 3 × Fin n, A p.1 p.2 ≠ 0 →
      ∃ q : Fin 3 × Fin n, pos q < pos p ∧
        (A p.1 p.2).val ≤ (A q.1 q.2).val + 1 := by
  constructor
  · intro h p hp
    obtain ⟨r,j⟩ := p
    dsimp at hp ⊢
    have H := h r j
    have hv : (A r j).val ≠ 0 := by
      intro hz
      exact hp (Fin.ext hz)
    have Hlt : (A r j).val - 1 <
        (Finset.univ.filter fun q : Fin 3 × Fin n => pos q < pos (r,j)).sup
          (fun q => (A q.1 q.2).val + 1) := by omega
    obtain ⟨q,hq,hqv⟩ := Finset.lt_sup_iff.mp Hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨q,hq,by omega⟩
  · intro h r j
    by_cases hz : A r j = 0
    · simp [hz]
    · obtain ⟨q,hq,hv⟩ := h (r,j) hz
      apply le_trans hv
      apply Finset.le_sup (f := fun q : Fin 3 × Fin n => (A q.1 q.2).val + 1)
      simp [hq]

def Occ {n : ℕ} (A : Arr n) (v : Fin 3) (t : ℕ) : Prop :=
  ∃ p : Fin 3 × Fin n, pos p = t ∧ A p.1 p.2 = v

noncomputable def first {n : ℕ} (A : Arr n) (v : Fin 3) : ℕ := by
  classical
  exact if h : ∃ t, Occ A v t then Nat.find h else 0

lemma raw_occ {n : ℕ} (hn : 1 ≤ n) {A : Arr n} (hA : Raw A) (v : Fin 3) :
    ∃ t, Occ A v t := by
  have hc : 0 < cnt A v := by rw [hA.1 v]; omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact ⟨pos p,p,rfl,hp⟩

lemma first_spec {n : ℕ} {A : Arr n} {v : Fin 3} (h : ∃ t, Occ A v t) :
    Occ A v (first A v) := by
  classical
  simp only [first, dif_pos h]
  exact Nat.find_spec h

lemma first_le {n : ℕ} (A : Arr n) (p : Fin 3 × Fin n) :
    first A (A p.1 p.2) ≤ pos p := by
  classical
  have h : ∃ t, Occ A (A p.1 p.2) t := ⟨pos p,p,rfl,rfl⟩
  simp only [first, dif_pos h]
  exact Nat.find_min' h ⟨p,rfl,rfl⟩

lemma first_inj {n : ℕ} (hn : 1 ≤ n) {A : Arr n} (hA : Raw A) :
    Function.Injective (first A) := by
  intro x y hxy
  obtain ⟨p,hp,hx⟩ := first_spec (raw_occ hn hA x)
  obtain ⟨q,hq,hy⟩ := first_spec (raw_occ hn hA y)
  have hpq : p = q := by
    have he : pos p = pos q := by omega
    have hn0 : 0 < n := by omega
    have hdiv : pos p / n = p.1.val := by
      dsimp [pos]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt p.2.isLt]
      simp
    have hdivq : pos q / n = q.1.val := by
      dsimp [pos]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt q.2.isLt]
      simp
    have hr : p.1 = q.1 := Fin.ext (by rw [← hdiv, ← hdivq, he])
    apply Prod.ext hr
    apply Fin.ext
    dsimp [pos] at he
    rw [hr] at he
    omega
  subst q
  exact hx.symm.trans hy

noncomputable def rankN {n : ℕ} (A : Arr n) (v : Fin 3) : ℕ :=
  (Finset.univ.filter fun w : Fin 3 => first A w < first A v).card

lemma rankN_lt {n : ℕ} (A : Arr n) (v : Fin 3) : rankN A v < 3 := by
  classical
  have hs : (Finset.univ.filter fun w : Fin 3 => first A w < first A v) ⊆
      (Finset.univ.erase v) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro e
    subst w
    omega
  have hc := Finset.card_le_card hs
  have he : (Finset.univ.erase v).card = 2 := by simp
  unfold rankN
  omega

noncomputable def rank {n : ℕ} (A : Arr n) (v : Fin 3) : Fin 3 :=
  ⟨rankN A v, rankN_lt A v⟩

lemma rank_lt_of_first {n : ℕ} (A : Arr n) {x y : Fin 3}
    (h : first A x < first A y) : rank A x < rank A y := by
  classical
  change rankN A x < rankN A y
  unfold rankN
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    omega
  · intro he
    have hx : x ∈ (Finset.univ.filter fun w : Fin 3 => first A w < first A y) := by
      simp [h]
    rw [← he] at hx
    simp at hx

lemma rank_injective {n : ℕ} (hn : 1 ≤ n) {A : Arr n} (hA : Raw A) :
    Function.Injective (rank A) := by
  intro x y h
  by_contra hxy
  have hf : first A x ≠ first A y := fun e => hxy (first_inj hn hA e)
  rcases lt_or_gt_of_ne hf with hlt | hgt
  · exact (ne_of_lt (rank_lt_of_first A hlt)) h
  · exact (ne_of_lt (rank_lt_of_first A hgt)) h.symm

noncomputable def rankEquiv {n : ℕ} (hn : 1 ≤ n) {A : Arr n} (hA : Raw A) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (rank A) (Finite.injective_iff_bijective.mp (rank_injective hn hA))

def relabel {n : ℕ} (σ : Equiv.Perm (Fin 3)) (A : Arr n) : Arr n :=
  fun r j => σ (A r j)

lemma relabel_cnt {n : ℕ} (σ : Equiv.Perm (Fin 3)) (A : Arr n) (v : Fin 3) :
    cnt (relabel σ A) (σ v) = cnt A v := by
  unfold cnt relabel
  congr 1
  ext p
  simp

lemma relabel_raw {n : ℕ} (σ : Equiv.Perm (Fin 3)) {A : Arr n} (hA : Raw A) :
    Raw (relabel σ A) := by
  constructor
  · intro v
    obtain ⟨w,rfl⟩ := σ.surjective v
    rw [relabel_cnt]
    exact hA.1 w
  · intro j
    have h := hA.2 j
    exact ⟨fun e => h.1 (σ.injective e), fun e => h.2 (σ.injective e)⟩

lemma relabel_first {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin 3))
    {A : Arr n} (hA : Raw A) (v : Fin 3) :
    first (relabel σ A) (σ v) = first A v := by
  apply le_antisymm
  · obtain ⟨p,hp,hv⟩ := first_spec (raw_occ hn hA v)
    have H := first_le (relabel σ A) p
    simpa [relabel, hv, hp] using H
  · obtain ⟨p,hp,hv⟩ := first_spec (raw_occ hn (relabel_raw σ hA) (σ v))
    have hv' : A p.1 p.2 = v := σ.injective hv
    have H := first_le A p
    simpa [hv',hp] using H

lemma normalize_canon {n : ℕ} (hn : 1 ≤ n) {A : Arr n} (hA : Raw A) :
    Canon (relabel (rankEquiv hn hA) A) := by
  rw [canon_iff]
  intro p hp
  let v := A p.1 p.2
  let k := rank A v
  have hk : k.val ≠ 0 := by
    intro e
    apply hp
    exact Fin.ext e
  let l : Fin 3 := ⟨k.val - 1, by have := k.isLt; omega⟩
  obtain ⟨w,hw⟩ := (rankEquiv hn hA).surjective l
  have hw' : rank A w = l := hw
  have hlt : rank A w < rank A v := by
    rw [hw']
    change k.val - 1 < k.val
    omega
  have hf : first A w < first A v := by
    by_contra h
    have hle : first A v ≤ first A w := by omega
    rcases lt_or_eq_of_le hle with h1 | h1
    · have := rank_lt_of_first A h1
      omega
    · have hvw := first_inj hn hA h1
      rw [hvw] at hlt
      exact lt_irrefl _ hlt
  obtain ⟨q,hq,hqw⟩ := first_spec (raw_occ hn hA w)
  refine ⟨q, ?_, ?_⟩
  · have := first_le A p
    dsimp [v] at hf
    omega
  · change (rank A (A p.1 p.2)).val ≤ (rank A (A q.1 q.2)).val + 1
    rw [hqw, hw']
    change k.val ≤ k.val - 1 + 1
    omega

lemma finite_strictMono_id :
    ∀ σ : Equiv.Perm (Fin 3),
      (∀ x y : Fin 3, x < y → σ x < σ y) → ∀ x, σ x = x := by
  decide +kernel

lemma canonical_order {n : ℕ} (hn : 1 ≤ n) {A : Arr n}
    (hA : Raw A) (hc : Canon A) :
    ∀ x y : Fin 3, x < y → first A x < first A y := by
  let z : Fin 3 × Fin n := (0, ⟨0, by omega⟩)
  have hzpos : pos z = 0 := by simp [z,pos]
  have hz : A z.1 z.2 = 0 := by
    by_contra h
    obtain ⟨q,hq,_⟩ := (canon_iff A).mp hc z h
    omega
  have h0 : first A 0 = 0 := by
    have := first_le A z
    rw [hz,hzpos] at this
    omega
  obtain ⟨p1,hp1,hp1v⟩ := first_spec (raw_occ hn hA 1)
  have h01 : first A 0 < first A 1 := by
    rw [h0]
    by_contra h
    have he : pos p1 = 0 := by omega
    obtain ⟨q,hq,_⟩ := (canon_iff A).mp hc p1 (by rw [hp1v]; decide)
    omega
  obtain ⟨p2,hp2,hp2v⟩ := first_spec (raw_occ hn hA 2)
  obtain ⟨q,hq,hqv⟩ := (canon_iff A).mp hc p2 (by rw [hp2v]; decide)
  rw [hp2v] at hqv
  have hqle := first_le A q
  have h12 : first A 1 < first A 2 := by
    generalize he : A q.1 q.2 = v at hqv hqle
    fin_cases v
    · simp at hqv
    · change first A 1 ≤ pos q at hqle
      omega
    · change first A 2 ≤ pos q at hqle
      omega
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all <;> omega

lemma canonical_relabel_unique {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin 3)) {A : Arr n}
    (hA : Raw A) (hc : Canon A) (hc' : Canon (relabel σ A)) :
    ∀ x, σ x = x := by
  apply finite_strictMono_id σ
  intro x y hxy
  have h1 := canonical_order hn hA hc x y hxy
  by_contra h
  have hne : σ x ≠ σ y := fun e => (ne_of_lt hxy) (σ.injective e)
  have hlt : σ y < σ x := lt_of_le_of_ne (le_of_not_gt h) hne.symm
  have h2 := canonical_order hn (relabel_raw σ hA) hc' (σ y) (σ x) hlt
  rw [relabel_first hn σ hA, relabel_first hn σ hA] at h2
  omega

lemma valid_iff {n : ℕ} (A : Arr n) : Valid n A ↔ Raw A ∧ Canon A := by
  constructor
  · rintro ⟨hc,hv,hcan⟩
    refine ⟨⟨hc,?_⟩,hcan⟩
    intro j
    exact ⟨hv 0 j, hv 1 j⟩
  · rintro ⟨⟨hc,hv⟩,hcan⟩
    refine ⟨hc,?_,hcan⟩
    intro r j
    fin_cases r
    · try exact (hv j).1
    · try exact (hv j).2

lemma rawCount_six {n : ℕ} (hn : 1 ≤ n) : rawCount n = 6 * a n := by
  classical
  let F : Equiv.Perm (Fin 3) × {A : Arr n // Valid n A} → {A : Arr n // Raw A} :=
    fun p => ⟨relabel p.1 p.2.1, relabel_raw p.1 ((valid_iff p.2.1).mp p.2.2).1⟩
  have hinj : Function.Injective F := by
    rintro ⟨σ,B⟩ ⟨τ,C⟩ h
    have he : relabel σ B.1 = relabel τ C.1 := congrArg Subtype.val h
    let ρ : Equiv.Perm (Fin 3) := σ.trans τ.symm
    have hrel : relabel ρ B.1 = C.1 := by
      funext r j
      apply τ.injective
      have := congrFun (congrFun he r) j
      simpa [relabel,ρ] using this
    have hB := (valid_iff B.1).mp B.2
    have hC := (valid_iff C.1).mp C.2
    have hρ : ∀ x, ρ x = x :=
      canonical_relabel_unique hn ρ hB.1 hB.2 (by rw [hrel]; exact hC.2)
    have hBC : B.1 = C.1 := by
      rw [← hrel]
      funext r j
      exact (hρ (B.1 r j)).symm
    have hστ : σ = τ := by
      apply Equiv.ext
      intro x
      obtain ⟨p,_,hp⟩ := first_spec (raw_occ hn hB.1 x)
      have := congrFun (congrFun he p.1) p.2
      simpa [relabel, ← hBC, hp] using this
    subst τ
    have : B = C := Subtype.ext hBC
    subst C
    rfl
  have hsurj : Function.Surjective F := by
    rintro ⟨A,hA⟩
    let σ := rankEquiv hn hA
    let B := relabel σ A
    have hB : Valid n B := (valid_iff B).mpr
      ⟨relabel_raw σ hA, normalize_canon hn hA⟩
    refine ⟨(σ.symm,⟨B,hB⟩),?_⟩
    apply Subtype.ext
    funext r j
    simp [F,B,relabel]
  have hc := Fintype.card_congr (Equiv.ofBijective F ⟨hinj,hsurj⟩)
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at hc
  simpa [rawCount,a,Arr,Nat.factorial] using hc.symm

lemma a_cast {n : ℕ} (hn : 1 ≤ n) : 6 * (a n : ℚ) = bb n := by
  rw [← rawCount_formula, rawCount_six hn]
  push_cast
  rfl

end OMA.S_oeis_a265233_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a265233_c2.main := by
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n-4,by omega⟩
  have H := OMA.S_oeis_a265233_c2.bb_rec (k+1)
  have h4 := OMA.S_oeis_a265233_c2.a_cast (n := k+4) (by omega)
  have h3 := OMA.S_oeis_a265233_c2.a_cast (n := k+3) (by omega)
  have h2 := OMA.S_oeis_a265233_c2.a_cast (n := k+2) (by omega)
  have h1 := OMA.S_oeis_a265233_c2.a_cast (n := k+1) (by omega)
  simp only [show k+4-1=k+3 by omega, show k+4-2=k+2 by omega,
    show k+4-3=k+1 by omega]
  rw [show k+1+3=k+4 by omega, show k+1+2=k+3 by omega,
      show k+1+1=k+2 by omega] at H
  rw [← h4,← h3,← h2,← h1] at H
  have HQ :
      ((k+4 : ℕ) : ℚ)^2 * OMA.S_oeis_a265233_c2.a (k+4) +
      (-19 * ((k+4 : ℕ) : ℚ)^2 + 19 * ((k+4 : ℕ) : ℚ) - 6) *
        OMA.S_oeis_a265233_c2.a (k+3) +
      96 * (((k+4 : ℕ) : ℚ)-1)^2 * OMA.S_oeis_a265233_c2.a (k+2) -
      144 * (((k+4 : ℕ) : ℚ)-1) * (((k+4 : ℕ) : ℚ)-2) *
        OMA.S_oeis_a265233_c2.a (k+1) = 0 := by
    push_cast at H ⊢
    linear_combination H / 6
  exact_mod_cast HQ
