import OMAReductions.R_oeis_a305317_R1_H1_R1_H2_R1

-- Step oeis-a305317.R1.H1.R1.H2.R1.H2
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a305317_R1_H1_R1_H2_R1.H2 := by
  intro t m a ht hm hd
  constructor
  · intro h4
    have h : 4 ∣ a ^ 2 + t ^ 2 := h4.trans hd
    have hz : (a ^ 2 + t ^ 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd h
    have key : ∀ x y : Fin 4, y.val % 2 = 1 → (x.val ^ 2 + y.val ^ 2) % 4 ≠ 0 := by
      decide
    have ht4 : (t % 4) % 2 = 1 := by omega
    have hk := key ⟨a % 4, Nat.mod_lt _ (by decide)⟩ ⟨t % 4, Nat.mod_lt _ (by decide)⟩ ht4
    apply hk
    simpa [Nat.add_mod, Nat.pow_mod] using hz
  · have hmt : Nat.Coprime m t := by
      let d := Nat.gcd m t
      have hdm : d ∣ m := Nat.gcd_dvd_left m t
      have hdt : d ∣ t := Nat.gcd_dvd_right m t
      have h2 : d ∣ 2 * m := dvd_mul_of_dvd_right hdm 2
      have h3 : d ∣ 3 * t := dvd_mul_of_dvd_right hdt 3
      have h1 : d ∣ 1 := by
        rcases hm with hm | hm
        · have := Nat.dvd_sub (m := 2 * m) (n := 3 * t) h2 h3
          rwa [show 2 * m - 3 * t = 1 by omega] at this
        · have := Nat.dvd_sub (m := 3 * t) (n := 2 * m) h3 h2
          rwa [show 3 * t - 2 * m = 1 by omega] at this
      exact Nat.dvd_one.mp h1
    let d := Nat.gcd m a
    have hdm : d ∣ m := Nat.gcd_dvd_left m a
    have hda : d ∣ a := Nat.gcd_dvd_right m a
    have hsum : d ∣ a ^ 2 + t ^ 2 := hdm.trans hd
    have ha2 : d ∣ a ^ 2 := dvd_pow hda (by decide)
    have ht2 : d ∣ t ^ 2 := (Nat.dvd_add_right ha2).mp hsum
    have hcop : Nat.Coprime d (t ^ 2) :=
      (Nat.Coprime.coprime_dvd_left hdm hmt).pow_right 2
    have : d ∣ 1 := by
      have hg := Nat.dvd_gcd (dvd_refl d) ht2
      rwa [hcop.gcd_eq_one] at hg
    exact Nat.dvd_one.mp this
