import OMAReductions.R_mo_315708_R1

private lemma finrank_dvd_of_le {A C : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ C] (hAC : A ≤ C) :
    Module.finrank ℚ A ∣ Module.finrank ℚ C := by
  letI : Algebra A C := (IntermediateField.inclusion hAC).toAlgebra
  haveI : IsScalarTower ℚ A C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ⟨Module.finrank A C, (Module.finrank_mul_finrank ℚ A C).symm⟩

theorem OMA.solution : OMA.R_mo_315708_R1.H1 := by
  intro A B C hfin hAC hBC hgcd
  have hAdvd : Module.finrank ℚ A ∣ Module.finrank ℚ C := finrank_dvd_of_le hAC
  have hBdvd : Module.finrank ℚ B ∣ Module.finrank ℚ C := finrank_dvd_of_le hBC
  have hlcm_dvd : Nat.lcm (Module.finrank ℚ A) (Module.finrank ℚ B) ∣ Module.finrank ℚ C :=
    Nat.lcm_dvd hAdvd hBdvd
  have hCpos : 0 < Module.finrank ℚ C := Module.finrank_pos
  have hlcm_le : Nat.lcm (Module.finrank ℚ A) (Module.finrank ℚ B) ≤ Module.finrank ℚ C :=
    Nat.le_of_dvd hCpos hlcm_dvd
  have hprod :
      Nat.gcd (Module.finrank ℚ A) (Module.finrank ℚ B) *
        Nat.lcm (Module.finrank ℚ A) (Module.finrank ℚ B) =
      Module.finrank ℚ A * Module.finrank ℚ B :=
    Nat.gcd_mul_lcm _ _
  calc
    Module.finrank ℚ A * Module.finrank ℚ B
        = Nat.gcd (Module.finrank ℚ A) (Module.finrank ℚ B) *
            Nat.lcm (Module.finrank ℚ A) (Module.finrank ℚ B) := hprod.symm
    _ ≤ 2 * Module.finrank ℚ C := Nat.mul_le_mul hgcd hlcm_le
