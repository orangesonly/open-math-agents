import OMAReductions.R_oeis_a386885_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a386885.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

open OMA.S_oeis_a386885 (step)

theorem OMA.solution : OMA.R_oeis_a386885_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x
  dsimp
  let f := fun y : ℤ => -((if y % 2 = 0 then y else 3 * y + 1) / 2)
  intro i
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih
    let y := f^[i] x
    have hy : y = step^[k] x := hk
    by_cases he : y % 2 = 0
    · refine ⟨k + 1, ?_⟩
      have hf : f y = step y := by
        dsimp [f, step]
        simp [he]
      calc
        f^[i + 1] x = f (f^[i] x) := Function.iterate_succ_apply' f i x
        _ = f y := rfl
        _ = step y := hf
        _ = step (step^[k] x) := by rw [hy]
        _ = step^[k + 1] x := (Function.iterate_succ_apply' step k x).symm
    · refine ⟨k + 2, ?_⟩
      have hodd : y % 2 = 1 := by omega
      have hstep : step y = 3 * y + 1 := by
        dsimp [step]
        simp [he]
      have heven : (3 * y + 1) % 2 = 0 := by omega
      have hf : f y = step (step y) := by
        dsimp [f, step]
        simp [he, heven]
      calc
        f^[i + 1] x = f y := Function.iterate_succ_apply' f i x
        _ = step (step y) := hf
        _ = step (step (step^[k] x)) := by rw [hy]
        _ = step^[k + 2] x := by
          rw [Function.iterate_succ_apply' step (k + 1) x, Function.iterate_succ_apply' step k x]
