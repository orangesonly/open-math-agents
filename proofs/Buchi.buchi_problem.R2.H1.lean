import OMAReductions.R_Buchi_buchi_problem_R2

theorem OMA.solution : OMA.R_Buchi_buchi_problem_R2.H1 := by
  intro t a ht hgap hs1 hs2
  obtain ⟨r1, hr1⟩ := hs1
  obtain ⟨r2, hr2⟩ := hs2
  set u : ℤ := |r1|
  set v : ℤ := |r2|
  have hu : 0 ≤ u := abs_nonneg r1
  have hv : 0 ≤ v := abs_nonneg r2
  have hu2 : u ^ 2 = t ^ 2 + a := by
    dsimp [u]
    rw [sq_abs, pow_two, hr1]
  have hv2 : v ^ 2 = (t + 1) ^ 2 + a := by
    dsimp [v]
    rw [sq_abs, pow_two, hr2]
  have hfac : (v - u) * (v + u) = 2 * t + 1 := by
    nlinarith [hu2, hv2]
  have hpos : 0 < v - u := by
    by_contra hle
    push_neg at hle
    have : (v - u) * (v + u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by omega)
    omega
  have hne2 : v - u ≠ 2 := by
    intro h2
    rw [h2] at hfac
    omega
  by_cases h1 : v - u = 1
  · rw [h1, one_mul] at hfac
    have hut : u = t := by omega
    nlinarith [hu2, hut]
  · have hge3 : 3 ≤ v - u := by omega
    have hmul : 3 * (v + u) ≤ (v - u) * (v + u) :=
      mul_le_mul_of_nonneg_right hge3 (by omega)
    have h3u : 3 * u + 4 ≤ t := by omega
    have h4u2 : t ^ 2 ≤ 4 * u ^ 2 := by nlinarith [hu2, hgap]
    have h9u2 : 9 * u ^ 2 ≤ (t - 4) ^ 2 := by nlinarith [hu, h3u]
    nlinarith [hu, h3u, h4u2, h9u2]
