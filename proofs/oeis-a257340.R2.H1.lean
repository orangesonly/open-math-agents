import OMAReductions.R_oeis_a257340_R2

open OMA.S_oeis_a257340

/-- The eligible set at cell `n` is nonempty once all earlier values are positive:
a prime bigger than all of them is positive, unused, and coprime to every earlier value. -/
private lemma eligible_nonempty (b : ℕ → ℕ) (n : ℕ) (hpos : ∀ j < n, 0 < b j) :
    ∃ v, Eligible b n v := by
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes ((Finset.range n).sup b + 1)
  have hbig : ∀ j < n, b j < p := by
    intro j hj
    have := Finset.le_sup (f := b) (Finset.mem_range.mpr hj)
    omega
  refine ⟨p, hp.pos, ?_, ?_⟩
  · intro j hj h
    have := hbig j hj
    omega
  · intro j hj _
    have hnd : ¬ p ∣ b j := Nat.not_dvd_of_pos_of_lt (hpos j hj) (hbig j hj)
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd

/-- The greedy value at cell `n`, given the earlier values `b`. -/
private noncomputable def nxt (b : ℕ → ℕ) (n : ℕ) : ℕ :=
  open Classical in
  if h : ∃ v, Eligible b n v then @Nat.find _ (fun _ => Classical.propDecidable _) h else 1

private lemma nxt_spec (b : ℕ → ℕ) (n : ℕ) (hpos : ∀ j < n, 0 < b j) :
    IsLeast {v : ℕ | Eligible b n v} (nxt b n) := by
  classical
  have h := eligible_nonempty b n hpos
  unfold nxt
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun v hv => Nat.find_min' h hv⟩

private noncomputable def A (n : ℕ) : ℕ :=
  if n = 0 then 1 else nxt (fun j => if j < n then A j else 0) n
termination_by n
decreasing_by assumption

private lemma A_zero : A 0 = 1 := by
  rw [A]; simp

private lemma A_succ (n : ℕ) : A (n + 1) = nxt (fun j => if j < n + 1 then A j else 0) (n + 1) := by
  rw [A]; simp

private lemma A_pos : ∀ n, 0 < A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · rw [A_zero]; exact Nat.one_pos
    · have hpos : ∀ j < m + 1, 0 < (if j < m + 1 then A j else 0) := by
        intro j hj; rw [if_pos hj]; exact ih j hj
      have hs := nxt_spec (fun j => if j < m + 1 then A j else 0) (m + 1) hpos
      rw [A_succ]
      exact hs.1.1

theorem OMA.solution : OMA.R_oeis_a257340_R2.H1 := by
  refine ⟨A, A_zero, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [A_succ]
  have hpos : ∀ j < m + 1, 0 < (if j < m + 1 then A j else 0) := by
    intro j hj; rw [if_pos hj]; exact A_pos j
  have hs := nxt_spec (fun j => if j < m + 1 then A j else 0) (m + 1) hpos
  -- Eligible depends on earlier values only, which agree
  have hiff : ∀ v, Eligible (fun j => if j < m + 1 then A j else 0) (m + 1) v ↔ Eligible A (m + 1) v := by
    intro v
    unfold Eligible
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, ?_⟩
      · intro j hj; have := h2 j hj; simpa [hj] using this
      · intro j hj hadj; have := h3 j hj hadj; simpa [hj] using this
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, ?_⟩
      · intro j hj; simpa [hj] using h2 j hj
      · intro j hj hadj; simpa [hj] using h3 j hj hadj
  refine ⟨(hiff _).mp hs.1, ?_⟩
  intro v hv
  exact hs.2 ((hiff v).mpr hv)
