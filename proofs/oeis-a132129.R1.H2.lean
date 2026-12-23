import OMAReductions.R_oeis_a132129_R1

private lemma ofDigits_modEq_sum (n : ℕ) (hn : 1 < n) :
    ∀ l : List ℕ, Nat.ofDigits n l ≡ l.sum [MOD n - 1]
  | [] => by simp [Nat.ModEq]
  | a :: t => by
    have ih := ofDigits_modEq_sum n hn t
    have hbase : n ≡ 1 [MOD n - 1] := by
      have h1 : n = (n - 1) + 1 := by omega
      rw [h1]
      simp [Nat.ModEq]
    simp only [Nat.ofDigits_cons, List.sum_cons]
    have hmul : n * Nat.ofDigits n t ≡ 1 * t.sum [MOD n - 1] := hbase.mul ih
    simpa using (Nat.ModEq.refl a).add hmul

theorem OMA.solution : OMA.R_oeis_a132129_R1.H2 := by
  intro n p hn hp hnd
  have hsub : (Nat.digits n p).toFinset ⊆ Finset.range n := by
    intro d hd
    rw [Finset.mem_range]
    rw [List.mem_toFinset] at hd
    exact Nat.digits_lt_base (by omega) hd
  have hcard_eq : (Nat.digits n p).toFinset.card = (Nat.digits n p).length :=
    List.toFinset_card_of_nodup hnd
  have hlen_le : (Nat.digits n p).length ≤ n := by
    calc (Nat.digits n p).length
        = (Nat.digits n p).toFinset.card := hcard_eq.symm
      _ ≤ (Finset.range n).card := Finset.card_le_card hsub
      _ = n := Finset.card_range n
  by_contra hlt
  have hlen : (Nat.digits n p).length = n := by omega
  have hfin_eq : (Nat.digits n p).toFinset = Finset.range n :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, hlen, Finset.card_range])
  have hsum_eq : (Nat.digits n p).sum = n * (n - 1) / 2 := by
    calc (Nat.digits n p).sum
        = ∑ d ∈ (Nat.digits n p).toFinset, d := (by simpa using (List.sum_toFinset (fun d : ℕ => d) hnd).symm)
      _ = ∑ d ∈ Finset.range n, d := by rw [hfin_eq]
      _ = n * (n - 1) / 2 := Finset.sum_range_id n
  have hmod : p ≡ n * (n - 1) / 2 [MOD n - 1] := by
    have h1 := ofDigits_modEq_sum n (by omega) (Nat.digits n p)
    rwa [Nat.ofDigits_digits n p, hsum_eq] at h1
  let g : ℕ := if Even n then n - 1 else (n - 1) / 2
  have hg_ge : 2 ≤ g := by
    dsimp [g]
    split_ifs with he
    · omega
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
      omega
  have hg_le : g ≤ n - 1 := by
    dsimp [g]
    split_ifs <;> omega
  have hg_dvd_nm1 : g ∣ n - 1 := by
    dsimp [g]
    split_ifs with he
    · exact dvd_refl _
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
      refine ⟨2, ?_⟩
      omega
  have hg_dvd_sum : g ∣ n * (n - 1) / 2 := by
    dsimp [g]
    split_ifs with he
    · obtain ⟨k, hk⟩ := he
      refine ⟨k, ?_⟩
      have h2 : n * (n - 1) = 2 * (k * (n - 1)) := by
        have : n = 2 * k := by omega
        rw [this]; ring
      rw [h2, Nat.mul_div_cancel_left _ (by omega)]
      ring
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
      refine ⟨n, ?_⟩
      have h2 : n * (n - 1) = 2 * (n * k) := by
        have : n - 1 = 2 * k := by omega
        rw [this]; ring
      rw [h2, Nat.mul_div_cancel_left _ (by omega)]
      have h3 : (n - 1) / 2 = k := by omega
      rw [h3]; ring
  have hmod_g : p ≡ n * (n - 1) / 2 [MOD g] := hmod.of_dvd hg_dvd_nm1
  have hg_dvd_p : g ∣ p := (Nat.ModEq.dvd_iff hmod_g (dvd_refl g)).mpr hg_dvd_sum
  rcases hp.eq_one_or_self_of_dvd g hg_dvd_p with h1 | h2
  · omega
  · have hp_lt : p < n := by omega
    have hdig : Nat.digits n p = [p] := Nat.digits_of_lt n p (hp.ne_zero) hp_lt
    rw [hdig] at hlen
    simp at hlen
    omega
