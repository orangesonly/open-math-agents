import OMAReductions.R_oeis_a219963_R1

open OMA.S_oeis_a219963

private lemma sqrt_eq_of {x k : ℕ} (h1 : k * k ≤ x) (h2 : x < (k + 1) * (k + 1)) :
    Nat.sqrt x = k :=
  ((Nat.eq_sqrt).2 ⟨h1, h2⟩).symm

private lemma csqrt_eq_succ {x k : ℕ} (h1 : k * k < x) (h2 : x < (k + 1) * (k + 1)) :
    csqrt x = k + 1 := by
  have hs : Nat.sqrt x = k := sqrt_eq_of (le_of_lt h1) h2
  unfold csqrt
  rw [hs, if_neg]
  intro h
  nlinarith

private lemma iter2 (f : ℕ → ℕ) (x : ℕ) : f^[2] x = f (f x) := by
  simp [Function.iterate_succ_apply']

private lemma iter3 (f : ℕ → ℕ) (x : ℕ) : f^[3] x = f (f (f x)) := by
  simp [Function.iterate_succ_apply']

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a219963_R1.H1 := by
  intro t ht
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
  -- floor path for L t
  have s1 : Nat.sqrt ((s+4) * (s+4) + (s+4) + 2) = s+4 := sqrt_eq_of (by nlinarith) (by nlinarith)
  have f1 : gFloor ((s+4) * (s+4) + (s+4) + 2) = (s+4) * (s+4) + 2 * (s+4) := by
    unfold gFloor; rw [s1]
    have e : (s+4) * (s+4) + (s+4) + 2 - (s+4) ^ 2 = (s+4) + 2 := by rw [sq]; omega
    rw [e]; ring
  have s2 : Nat.sqrt ((s+4) * (s+4) + 2 * (s+4)) = s+4 := sqrt_eq_of (by nlinarith) (by nlinarith)
  have f2 : gFloor ((s+4) * (s+4) + 2 * (s+4)) = 2 * (s+4) ^ 2 := by
    unfold gFloor; rw [s2]
    have e : (s+4) * (s+4) + 2 * (s+4) - (s+4) ^ 2 = 2 * (s+4) := by rw [sq]; omega
    rw [e]; ring
  -- floor path for L t + 1
  have s3 : Nat.sqrt ((s+4) * (s+4) + (s+4) + 2 + 1) = s+4 := sqrt_eq_of (by nlinarith) (by nlinarith)
  have f3 : gFloor ((s+4) * (s+4) + (s+4) + 2 + 1) = (s+4) * (s+4) + 3 * (s+4) := by
    unfold gFloor; rw [s3]
    have e : (s+4) * (s+4) + (s+4) + 2 + 1 - (s+4) ^ 2 = (s+4) + 3 := by rw [sq]; omega
    rw [e]; ring
  have s4 : Nat.sqrt ((s+4) * (s+4) + 3 * (s+4)) = (s+4) + 1 := sqrt_eq_of (by nlinarith) (by nlinarith)
  have f4 : gFloor ((s+4) * (s+4) + 3 * (s+4)) = ((s+4) + 1) * ((s+4) - 1) := by
    unfold gFloor; rw [s4]
    have e : (s+4) * (s+4) + 3 * (s+4) - ((s+4) + 1) ^ 2 = (s+4) - 1 := by
      have : ((s+4) + 1) ^ 2 = (s+4) * (s+4) + 2 * (s+4) + 1 := by ring
      omega
    rw [e]
  have s5 : Nat.sqrt (((s+4) + 1) * ((s+4) - 1)) = (s+4) - 1 := by
    rw [show (s+4) - 1 = s + 3 by omega, show (s+4) + 1 = s + 5 by omega]
    have e : (s + 5) * (s + 3) = (s + 3) * (s + 3) + 2 * (s + 3) := by ring
    rw [e]
    exact sqrt_eq_of (by nlinarith) (by nlinarith)
  have f5 : gFloor (((s+4) + 1) * ((s+4) - 1)) = 2 * ((s+4) - 1) ^ 2 := by
    unfold gFloor; rw [s5]
    rw [show (s+4) - 1 = s + 3 by omega, show (s+4) + 1 = s + 5 by omega]
    have e : (s + 5) * (s + 3) - (s + 3) ^ 2 = 2 * (s + 3) := by
      have : (s + 5) * (s + 3) = (s + 3) ^ 2 + 2 * (s + 3) := by ring
      omega
    rw [e]; ring
  -- ceil path for L t
  have c1 : csqrt ((s+4) * (s+4) + (s+4) + 2) = (s+4) + 1 := csqrt_eq_succ (by nlinarith) (by nlinarith)
  have g1 : gCeil ((s+4) * (s+4) + (s+4) + 2) = ((s+4) + 1) * ((s+4) - 1) := by
    unfold gCeil; rw [c1]
    have e : ((s+4) + 1) ^ 2 - ((s+4) * (s+4) + (s+4) + 2) = (s+4) - 1 := by
      have : ((s+4) + 1) ^ 2 = (s+4) * (s+4) + 2 * (s+4) + 1 := by ring
      omega
    rw [e]
  have c2 : csqrt (((s+4) + 1) * ((s+4) - 1)) = s+4 := by
    rw [show (s+4) - 1 = s + 3 by omega, show (s+4) + 1 = s + 5 by omega]
    have e : (s + 5) * (s + 3) = (s + 3) * (s + 3) + 2 * (s + 3) := by ring
    rw [e]
    have := csqrt_eq_succ (k := s + 3) (x := (s + 3) * (s + 3) + 2 * (s + 3)) (by nlinarith) (by nlinarith)
    rw [this]
  have g2 : gCeil (((s+4) + 1) * ((s+4) - 1)) = s+4 := by
    unfold gCeil; rw [c2]
    have e41 : ((s+4) + 1) * ((s+4) - 1) + 1 = (s+4) * (s+4) := by
      rw [show (s+4) - 1 = s + 3 by omega]; ring
    have e : (s+4) ^ 2 - ((s+4) + 1) * ((s+4) - 1) = 1 := by rw [sq]; omega
    rw [e, mul_one]
  -- ceil path for L t + 1
  have c3 : csqrt ((s+4) * (s+4) + (s+4) + 2 + 1) = (s+4) + 1 := csqrt_eq_succ (by nlinarith) (by nlinarith)
  have g3 : gCeil ((s+4) * (s+4) + (s+4) + 2 + 1) = ((s+4) + 1) * ((s+4) - 2) := by
    unfold gCeil; rw [c3]
    have e : ((s+4) + 1) ^ 2 - ((s+4) * (s+4) + (s+4) + 2 + 1) = (s+4) - 2 := by
      have : ((s+4) + 1) ^ 2 = (s+4) * (s+4) + 2 * (s+4) + 1 := by ring
      omega
    rw [e]
  have c4 : csqrt (((s+4) + 1) * ((s+4) - 2)) = s+4 := by
    rw [show (s+4) - 2 = s + 2 by omega, show (s+4) + 1 = s + 5 by omega]
    have e : (s + 5) * (s + 2) = (s + 3) * (s + 3) + (s + 1) := by ring
    rw [e]
    have := csqrt_eq_succ (k := s + 3) (x := (s + 3) * (s + 3) + (s + 1)) (by omega) (by nlinarith)
    rw [this]
  have g4 : gCeil (((s+4) + 1) * ((s+4) - 2)) = (s+4) * ((s+4) + 2) := by
    unfold gCeil; rw [c4]
    rw [show (s+4) - 2 = s + 2 by omega, show (s+4) + 1 = s + 5 by omega]
    have e : (s+4) ^ 2 - (s + 5) * (s + 2) = (s+4) + 2 := by
      have : (s+4) ^ 2 = (s + 5) * (s + 2) + ((s+4) + 2) := by ring
      omega
    rw [e]
  have c5 : csqrt ((s+4) * ((s+4) + 2)) = (s+4) + 1 := by
    have e : (s+4) * ((s+4) + 2) = (s+4) * (s+4) + 2 * (s+4) := by ring
    rw [e]
    exact csqrt_eq_succ (by nlinarith) (by nlinarith)
  have g5 : gCeil ((s+4) * ((s+4) + 2)) = (s+4) + 1 := by
    unfold gCeil; rw [c5]
    have e : ((s+4) + 1) ^ 2 - (s+4) * ((s+4) + 2) = 1 := by
      have : ((s+4) + 1) ^ 2 = (s+4) * ((s+4) + 2) + 1 := by ring
      omega
    rw [e, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show gCeil^[2] ((s+4) * (s+4) + (s+4) + 2) = s+4
    rw [iter2, g1, g2]
  · show gCeil^[3] ((s+4) * (s+4) + (s+4) + 2 + 1) = (s+4) + 1
    rw [iter3, g3, g4, g5]
  · show gFloor^[2] ((s+4) * (s+4) + (s+4) + 2) = 2 * (s+4) ^ 2
    rw [iter2, f1, f2]
  · show gFloor^[3] ((s+4) * (s+4) + (s+4) + 2 + 1) = 2 * ((s+4) - 1) ^ 2
    rw [iter3, f3, f4, f5]
