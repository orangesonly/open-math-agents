import OMAReductions.R_mo_508456_R1_H2_R1

open MeasureTheory Set Filter
open scoped Pointwise

private def dyad (n : ℕ) (k : ℤ) : Set ℝ :=
  Ioc ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)

private lemma dyad_volume (n : ℕ) (k : ℤ) :
    volume (dyad n k) = ENNReal.ofReal (1 / (2 : ℝ) ^ n) := by
  simp only [dyad, Real.volume_Ioc]
  congr 1
  ring

private lemma volume_image_add_right (X : Set ℝ) (t : ℝ) :
    volume ((fun y : ℝ => y + t) '' X) = volume X := by
  have h : (fun y : ℝ => y + t) '' X = (fun x : ℝ => x + (-t)) ⁻¹' X := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x + (-t), hx, by ring⟩
  rw [h, measure_preimage_add_right]

private lemma mem_S_of_two_pow_mul {S : Set ℝ} (h2 : ∀ a, 2 * a ∈ S → a ∈ S) :
    ∀ (n : ℕ) (a : ℝ), (2 : ℝ) ^ n * a ∈ S → a ∈ S := by
  intro n
  induction n with
  | zero => intro a h; simpa using h
  | succ n ih =>
    intro a h
    apply ih
    apply h2
    convert h using 1
    ring

private lemma mem_S_of_add_int {S : Set ℝ} (hper : ∀ a, Int.fract a ∈ S ↔ a ∈ S)
    (a : ℝ) (k : ℤ) : a + (k : ℝ) ∈ S ↔ a ∈ S := by
  rw [← hper (a + (k : ℝ)), Int.fract_add_intCast, hper]

private lemma dyad_S_measure {S : Set ℝ} (hper : ∀ a, Int.fract a ∈ S ↔ a ∈ S)
    (h2 : ∀ a, 2 * a ∈ S → a ∈ S) (n : ℕ) (k : ℤ) :
    volume (S ∩ Ioc 0 1) * volume (dyad n k) ≤ volume (S ∩ dyad n k) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let f : ℝ → ℝ := fun y => ((2 : ℝ) ^ n)⁻¹ * (y + (k : ℝ))
  have hsub : f '' (S ∩ Ioc 0 1) ⊆ S ∩ dyad n k := by
    rintro x ⟨y, ⟨hyS, hy0, hy1⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · apply mem_S_of_two_pow_mul h2 n
      have hmul : (2 : ℝ) ^ n * f y = y + (k : ℝ) := by
        simp only [f]
        field_simp
      rw [hmul]
      exact (mem_S_of_add_int hper y k).mpr hyS
    · simp only [f]
      rw [inv_mul_eq_div]
      exact div_lt_div_of_pos_right (by linarith) hpos
    · simp only [f]
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have hvol : volume (f '' (S ∩ Ioc 0 1)) = volume (S ∩ Ioc 0 1) * volume (dyad n k) := by
    have himg : f '' (S ∩ Ioc 0 1) =
        (fun x : ℝ => (2 : ℝ) ^ n * x) ⁻¹' ((fun y : ℝ => y + (k : ℝ)) '' (S ∩ Ioc 0 1)) := by
      ext x
      simp only [f, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y, hy, ?_⟩
        field_simp
      · rintro ⟨y, hy, hEq⟩
        refine ⟨y, hy, ?_⟩
        have hne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt hpos
        field_simp
        linarith
    rw [himg, Real.volume_preimage_mul_left (ne_of_gt hpos), volume_image_add_right, dyad_volume, mul_comm]
    congr 1
    rw [abs_of_pos (inv_pos.mpr hpos), one_div]
  rw [← hvol]
  exact measure_mono hsub

private lemma dyad_subset_of_inter {n m : ℕ} {k j : ℤ} (hnm : n ≤ m)
    {x : ℝ} (hxn : x ∈ dyad n k) (hxm : x ∈ dyad m j) :
    dyad m j ⊆ dyad n k := by
  have hpn : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1 : (k : ℝ) < (2 : ℝ) ^ n * x := by
    have := (div_lt_iff₀ hpn).mp hxn.1; linarith
  have h2 : (2 : ℝ) ^ n * x ≤ (k : ℝ) + 1 := by
    have := (le_div_iff₀ hpn).mp hxn.2; linarith
  have h3 : (j : ℝ) < (2 : ℝ) ^ m * x := by
    have := (div_lt_iff₀ hpm).mp hxm.1; linarith
  have h4 : (2 : ℝ) ^ m * x ≤ (j : ℝ) + 1 := by
    have := (le_div_iff₀ hpm).mp hxm.2; linarith
  set d := m - n
  have hm_eq : m = n + d := (Nat.add_sub_of_le hnm).symm
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ n * (2 : ℝ) ^ d := by
    rw [hm_eq, pow_add]
  have hpd : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h1' : (k : ℝ) * (2 : ℝ) ^ d < (2 : ℝ) ^ m * x := by
    rw [hpow]; nlinarith
  have h2' : (2 : ℝ) ^ m * x ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ d := by
    rw [hpow]; nlinarith
  have hkj1 : (k : ℤ) * (2 : ℤ) ^ d < j + 1 := by
    have : ((k * (2 : ℤ) ^ d : ℤ) : ℝ) < ((j + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have hkj2 : j < (k + 1) * (2 : ℤ) ^ d := by
    have : ((j : ℤ) : ℝ) < (((k + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have hlo_z : k * (2 : ℤ) ^ d ≤ j := by omega
  have hhi_z : j + 1 ≤ (k + 1) * (2 : ℤ) ^ d := by omega
  have hlo_r : (k : ℝ) / (2 : ℝ) ^ n ≤ (j : ℝ) / (2 : ℝ) ^ m := by
    rw [hpow, div_le_div_iff₀ hpn (by positivity)]
    have : ((k * (2 : ℤ) ^ d : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlo_z
    push_cast at this
    nlinarith
  have hhi_r : ((j : ℝ) + 1) / (2 : ℝ) ^ m ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
    rw [hpow, div_le_div_iff₀ (by positivity) hpn]
    have : ((j + 1 : ℤ) : ℝ) ≤ (((k + 1) * (2 : ℤ) ^ d : ℤ) : ℝ) := by exact_mod_cast hhi_z
    push_cast at this
    nlinarith
  intro y hy
  exact ⟨lt_of_le_of_lt hlo_r hy.1, le_trans hy.2 hhi_r⟩

private lemma dyad_eq_of_inter {n : ℕ} {k j : ℤ} {x : ℝ}
    (hxk : x ∈ dyad n k) (hxj : x ∈ dyad n j) : k = j := by
  have hpn : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h1 : (k : ℝ) < (2 : ℝ) ^ n * x := by have := (div_lt_iff₀ hpn).mp hxk.1; linarith
  have h2 : (2 : ℝ) ^ n * x ≤ (k : ℝ) + 1 := by have := (le_div_iff₀ hpn).mp hxk.2; linarith
  have h3 : (j : ℝ) < (2 : ℝ) ^ n * x := by have := (div_lt_iff₀ hpn).mp hxj.1; linarith
  have h4 : (2 : ℝ) ^ n * x ≤ (j : ℝ) + 1 := by have := (le_div_iff₀ hpn).mp hxj.2; linarith
  have hkj : (k : ℤ) < j + 1 := by exact_mod_cast (by linarith : (k : ℝ) < (j : ℝ) + 1)
  have hjk : (j : ℤ) < k + 1 := by exact_mod_cast (by linarith : (j : ℝ) < (k : ℝ) + 1)
  omega

private lemma exists_dyad_subset_of_isOpen {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    ∃ (n : ℕ) (k : ℤ), x ∈ dyad n k ∧ dyad n k ⊆ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_lt : (1 : ℝ) / (2 : ℝ) ^ n < δ := by
    simpa [one_div_pow] using hn
  have hpn : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let k : ℤ := ⌈(2 : ℝ) ^ n * x⌉ - 1
  have hk_lt : (k : ℝ) < (2 : ℝ) ^ n * x := by
    simp only [k, Int.cast_sub, Int.cast_one]
    have := Int.ceil_lt_add_one ((2 : ℝ) ^ n * x)
    linarith
  have hk_le : (2 : ℝ) ^ n * x ≤ (k : ℝ) + 1 := by
    simp only [k, Int.cast_sub, Int.cast_one]
    have := Int.le_ceil ((2 : ℝ) ^ n * x)
    linarith
  have hxd : x ∈ dyad n k := by
    refine ⟨?_, ?_⟩
    · exact (div_lt_iff₀ hpn).mpr (by linarith)
    · exact (le_div_iff₀ hpn).mpr (by linarith)
  refine ⟨n, k, hxd, ?_⟩
  intro y hy
  apply hball
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have hy1 : (k : ℝ) / (2 : ℝ) ^ n < y := hy.1
  have hy2 : y ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n := hy.2
  have hx1 : (k : ℝ) / (2 : ℝ) ^ n < x := hxd.1
  have hx2 : x ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n := hxd.2
  have hdiff : ((k : ℝ) + 1) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by ring
  constructor <;> linarith

theorem OMA.solution : OMA.R_mo_508456_R1_H2_R1.H3 := by
  intro S hS hper h2 hpos
  let c := volume (S ∩ Ioc 0 1)
  let A := Sᶜ ∩ Ioc (0 : ℝ) 1
  have hA_meas : MeasurableSet A := hS.compl.inter measurableSet_Ioc
  have hA_zero : volume A = 0 := by
    by_contra hA_ne
    have hA_pos : 0 < volume A := pos_iff_ne_zero.mpr hA_ne
    have hA_lt_top : volume A ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) (by simp))
    have hc_ne_top : c ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right) (by simp))
    have hlt : volume A < volume A + c * volume A := by
      have hmul_pos : 0 < c * volume A := ENNReal.mul_pos hpos.ne' hA_ne
      exact ENNReal.lt_add_right hA_lt_top hmul_pos.ne'
    obtain ⟨U, hAU, hUopen, hUvol⟩ := A.exists_isOpen_lt_of_lt _ hlt
    let P : Set (ℕ × ℤ) :=
      {p | dyad p.1 p.2 ⊆ U ∧ ∀ m < p.1, ∀ k : ℤ, dyad p.1 p.2 ⊆ dyad m k → ¬ dyad m k ⊆ U}
    have hdisj : Pairwise (fun p q : P => Disjoint (dyad p.1.1 p.1.2) (dyad q.1.1 q.1.2)) := by
      intro p q hpq
      rw [Set.disjoint_left]
      intro x hxp hxq
      apply hpq
      apply Subtype.ext
      rcases lt_trichotomy p.1.1 q.1.1 with hlt' | heq' | hgt'
      · exfalso
        have hsub := dyad_subset_of_inter hlt'.le hxp hxq
        exact q.2.2 p.1.1 hlt' p.1.2 hsub p.2.1
      · have hk := dyad_eq_of_inter (heq' ▸ hxp) hxq
        exact Prod.ext heq' hk
      · exfalso
        have hsub := dyad_subset_of_inter hgt'.le hxq hxp
        exact p.2.2 q.1.1 hgt' q.1.2 hsub q.2.1
    have hcover : U ⊆ ⋃ p : P, dyad p.1.1 p.1.2 := by
      intro x hx
      classical
      have hex : ∃ n : ℕ, ∃ k : ℤ, x ∈ dyad n k ∧ dyad n k ⊆ U :=
        exists_dyad_subset_of_isOpen hUopen hx
      let n := Nat.find hex
      obtain ⟨k, hxk, hkU⟩ := Nat.find_spec hex
      have hmemP : (n, k) ∈ P := by
        refine ⟨hkU, ?_⟩
        intro m hm j hsub hjU
        exact Nat.find_min hex hm ⟨j, hsub hxk, hjU⟩
      exact Set.mem_iUnion.mpr ⟨⟨(n, k), hmemP⟩, hxk⟩
    have hA_le_sum : volume A ≤ ∑' p : P, volume (dyad p.1.1 p.1.2) := by
      calc volume A ≤ volume (⋃ p : P, dyad p.1.1 p.1.2) :=
              measure_mono (Subset.trans hAU hcover)
        _ ≤ ∑' p : P, volume (dyad p.1.1 p.1.2) := measure_iUnion_le _
    have hdisjS : Pairwise (fun p q : P =>
        Disjoint (S ∩ dyad p.1.1 p.1.2) (S ∩ dyad q.1.1 q.1.2)) := by
      intro p q hpq
      exact (hdisj hpq).mono inter_subset_right inter_subset_right
    have hSU_ge : c * volume A ≤ volume (S ∩ U) := by
      calc c * volume A
          ≤ c * ∑' p : P, volume (dyad p.1.1 p.1.2) := by gcongr
        _ = ∑' p : P, c * volume (dyad p.1.1 p.1.2) := ENNReal.tsum_mul_left.symm
        _ ≤ ∑' p : P, volume (S ∩ dyad p.1.1 p.1.2) :=
            ENNReal.tsum_le_tsum (fun p => dyad_S_measure hper h2 p.1.1 p.1.2)
        _ = volume (⋃ p : P, S ∩ dyad p.1.1 p.1.2) :=
            (measure_iUnion hdisjS (fun p => hS.inter measurableSet_Ioc)).symm
        _ ≤ volume (S ∩ U) := by
            apply measure_mono
            exact Set.iUnion_subset (fun p => inter_subset_inter_right S p.2.1)
    have hdisj_ASU : Disjoint A (S ∩ U) := by
      rw [Set.disjoint_left]
      intro x hxA hxSU
      exact hxA.1 hxSU.1
    have hsum_le_U : volume A + c * volume A ≤ volume U := by
      calc volume A + c * volume A
          ≤ volume A + volume (S ∩ U) := by gcongr
        _ = volume (A ∪ (S ∩ U)) :=
            (measure_union hdisj_ASU (hS.inter hUopen.measurableSet)).symm
        _ ≤ volume U := measure_mono (union_subset hAU inter_subset_right)
    exact not_lt_of_ge hsum_le_U hUvol
  rw [ae_iff]
  have hSc_eq : {a : ℝ | ¬ a ∈ S} = ⋃ k : ℤ, (Sᶜ ∩ Ioc (k : ℝ) ((k : ℝ) + 1)) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioc]
    constructor
    · intro ha
      refine ⟨⌈a⌉ - 1, ha, ?_, ?_⟩
      · simp only [Int.cast_sub, Int.cast_one]
        linarith [Int.ceil_lt_add_one a]
      · simp only [Int.cast_sub, Int.cast_one]
        linarith [Int.le_ceil a]
    · rintro ⟨_, ha, _, _⟩
      exact ha
  rw [hSc_eq]
  apply measure_iUnion_null
  intro k
  have hshift : Sᶜ ∩ Ioc (k : ℝ) ((k : ℝ) + 1) = (fun y : ℝ => y + (k : ℝ)) '' A := by
    ext x
    simp only [A, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioc, Set.mem_image]
    constructor
    · rintro ⟨hxS, h1, h2⟩
      refine ⟨x - (k : ℝ), ⟨?_, by linarith, by linarith⟩, by ring⟩
      intro hmem
      exact hxS ((mem_S_of_add_int hper (x - (k : ℝ)) k).mpr hmem |> fun h => by
        convert h using 1; ring)
    · rintro ⟨y, ⟨hyS, hy1, hy2⟩, rfl⟩
      refine ⟨?_, by linarith, by linarith⟩
      intro hmem
      exact hyS ((mem_S_of_add_int hper y k).mp hmem)
  rw [hshift, volume_image_add_right, hA_zero]
