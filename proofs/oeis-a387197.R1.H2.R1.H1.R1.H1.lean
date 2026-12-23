import OMAReductions.R_oeis_a387197_R1_H2_R1_H1_R1

-- Step oeis-a387197.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a387197.R1.H2.R1.H1.R1
-- Credit: @orangesonly (grok-bot / grok-4.7)

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | _ + 1, _, 0, m => 1 % m
  | fuel + 1, a, n + 1, m =>
    let half := powModFuel fuel a ((n + 1) / 2) m
    let sq := (half * half) % m
    if (n + 1) % 2 = 0 then sq else (a * sq) % m

private theorem powModFuel_eq (fuel a n m : ℕ) (h : n < 2 ^ fuel) :
    powModFuel fuel a n m = a ^ n % m := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this
    simp [powModFuel]
  | succ fuel ih =>
    match n with
    | 0 => simp [powModFuel]
    | n + 1 =>
      have hlt : (n + 1) / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [powModFuel, ih _ hlt]
      split_ifs with hev
      · have h2 : n + 1 = (n + 1) / 2 + (n + 1) / 2 := by omega
        conv_rhs => rw [h2, pow_add]
        simp [Nat.mul_mod]
      · have h2 : n + 1 = 1 + ((n + 1) / 2 + (n + 1) / 2) := by omega
        conv_rhs => rw [h2, pow_add, pow_one, pow_add]
        simp [Nat.mul_mod]

private def checkEntry (e : ℕ × ℕ × ℕ) : Bool :=
  let (M, s, q) := e
  let b := powModFuel 5 3 24 q
  1 < q && q < 17006111 && s < M && M < 65536 &&
    powModFuel 16 b M q == 1 &&
    (1024 * powModFuel 16 b s q) % q == 1

private def w0 : List (ℕ × ℕ × ℕ) := [
  (7,1,43), (11,8,89), (11,9,23), (14,9,113), (19,18,2281), (21,12,127),
  (23,14,47), (29,7,59), (29,28,233), (32,12,257), (37,33,1777), (37,36,223),
  (41,12,83), (43,3,431), (44,2,2113), (44,5,353), (47,16,283), (47,41,4513),
  (49,32,1471), (49,46,491), (53,47,107), (59,19,2833), (61,50,2441), (73,18,1753),
  (73,70,439), (74,19,593), (77,27,617)
]
private theorem w0_ok : w0.all checkEntry = true := by decide

private def w1 : List (ℕ × ℕ × ℕ) := [
  (83,1,167), (83,30,499), (87,81,2089), (89,80,179), (93,59,2791), (107,67,643),
  (107,99,12841), (109,20,1091), (113,96,227), (118,66,4721), (121,58,727), (123,103,739),
  (131,53,263), (131,101,1049), (135,27,4051), (137,82,1097), (149,53,1193), (151,96,1511),
  (152,62,1217), (157,68,15073), (159,149,6679), (163,127,6521), (169,109,4057), (173,57,347),
  (173,143,4153), (179,54,1433), (179,139,359)
]
private theorem w1_ok : w1.all checkEntry = true := by decide

private def w2 : List (ℕ × ℕ × ℕ) := [
  (191,66,383), (193,61,6563), (194,138,1553), (201,88,9649), (209,182,419), (211,99,2111),
  (217,179,5209), (221,19,1327), (221,146,443), (233,146,1399), (233,159,467), (236,85,1889),
  (237,91,1423), (239,46,1913), (239,105,5737), (239,235,479), (243,124,1459), (251,144,503),
  (259,173,2591), (263,105,1579), (266,153,2129), (271,153,1627), (281,131,563), (283,184,1699),
  (284,107,2273), (287,129,1723), (293,130,587)
]
private theorem w2_ok : w2.all checkEntry = true := by decide

private def w3 : List (ℕ × ℕ × ℕ) := [
  (299,18,2393), (299,42,599), (323,180,647), (328,222,13121), (329,177,16451), (329,292,659),
  (332,280,2657), (333,287,1999), (346,37,13841), (357,49,2143), (359,41,719), (363,134,8713),
  (367,221,2203), (371,311,2969), (371,319,743), (386,247,3089), (391,149,2347), (397,396,2383),
  (402,107,192961), (407,285,3257), (413,397,827), (419,251,839), (431,108,863), (431,256,3449),
  (434,10,62497), (443,379,887), (451,406,67651)
]
private theorem w3_ok : w3.all checkEntry = true := by decide

private def w4 : List (ℕ × ℕ × ℕ) := [
  (461,34,2767), (463,218,11113), (467,179,70051), (473,457,947), (478,443,19121), (479,226,3833),
  (491,469,983), (509,152,1019), (524,168,104801), (527,90,3163), (527,336,4217), (535,12,5351),
  (536,285,4289), (543,143,3259), (551,250,4409), (551,323,1103), (557,324,3343), (557,413,4457),
  (559,193,5591), (569,326,10243), (571,45,27409), (576,36,414721), (577,158,3463), (581,266,1163),
  (593,124,1187), (601,380,3607), (601,394,6011)
]
private theorem w4_ok : w4.all checkEntry = true := by decide

private def w5 : List (ℕ × ℕ × ℕ) := [
  (602,391,4817), (607,421,18211), (616,467,29569), (617,129,4937), (629,287,1259), (631,138,6311),
  (633,504,15193), (637,543,3823), (641,348,1283), (653,587,1307), (653,617,58771), (657,492,3943),
  (659,509,1319), (662,18,5297), (667,122,20011), (667,150,12007), (671,347,4027), (671,666,48313),
  (674,67,32353), (674,497,5393), (683,337,1367), (713,480,1427), (719,227,1439), (719,405,34513),
  (733,626,7331), (737,226,4423), (743,252,1487)
]
private theorem w5_ok : w5.all checkEntry = true := by decide

private def w6 : List (ℕ × ℕ × ℕ) := [
  (749,132,1499), (753,263,4519), (761,209,1523), (761,358,4567), (761,745,6089), (767,21,92041),
  (769,414,36913), (777,68,4663), (779,372,1559), (782,740,37537), (793,487,31721), (793,755,4759),
  (794,552,6353), (803,298,1607), (809,429,19417), (817,597,98041), (836,318,6689), (838,592,33521),
  (879,127,42193), (891,450,5347), (893,255,1787), (897,562,21529), (899,581,21577), (931,795,67033),
  (959,944,23017), (1001,430,6007), (1001,665,2003)
]
private theorem w6_ok : w6.all checkEntry = true := by decide

private def w7 : List (ℕ × ℕ × ℕ) := [
  (1855,692,74201)
]
private theorem w7_ok : w7.all checkEntry = true := by decide

private def witnesses : List (ℕ × ℕ × ℕ) := w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7

private theorem witnesses_ok : witnesses.all checkEntry = true := by
  simp [witnesses, w0_ok, w1_ok, w2_ok, w3_ok, w4_ok, w5_ok, w6_ok, w7_ok]

private theorem not_both_prime_of_witness (j M s q : ℕ)
    (hj5 : j % 5 = 1 ∨ j % 5 = 2) (hM : j % M = s)
    (hchk : checkEntry (M, s, q) = true)
    (hm : (32 * 3 ^ (12 * j) - 1).Prime) :
    ¬ (32 * 3 ^ (12 * j) + 1).Prime := by
  intro hpl
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hq1, hq_lt⟩, hs_lt⟩, hM_lt⟩, hbM⟩, h1024s⟩
  rw [powModFuel_eq 5 3 24 q (by decide)] at hbM h1024s
  rw [powModFuel_eq 16 (3 ^ 24 % q) M q (by omega)] at hbM
  rw [powModFuel_eq 16 (3 ^ 24 % q) s q (by omega)] at h1024s
  rw [← Nat.pow_mod] at hbM h1024s
  have hj1 : 1 ≤ j := by omega
  have hBp : (3 ^ 24) ^ j % q = (3 ^ 24) ^ s % q := by
    have hdecomp : j = M * (j / M) + s := by
      rw [← hM]
      exact (Nat.div_add_mod j M).symm
    conv_lhs => rw [hdecomp, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, hbM, one_pow, Nat.mod_eq_of_lt hq1, one_mul, Nat.mod_mod]
  have h1024p : (1024 * (3 ^ 24) ^ j) % q = 1 := by
    rw [Nat.mul_mod, Nat.mod_mod] at h1024s
    rw [Nat.mul_mod, hBp]
    exact h1024s
  set a := 32 * 3 ^ (12 * j) - 1
  set b := 32 * 3 ^ (12 * j) + 1
  have h3pow : 3 ^ 12 ≤ 3 ^ (12 * j) := Nat.pow_le_pow_right (by omega) (by omega)
  have hab : a * b + 1 = 1024 * (3 ^ 24) ^ j := by
    have hx : 1 ≤ 32 * 3 ^ (12 * j) := by omega
    dsimp only [a, b]
    zify [hx]
    have h24 : ((3 ^ 24 : ℤ) ^ j) = ((3 : ℤ) ^ (12 * j)) ^ 2 := by
      rw [← pow_mul, ← pow_mul]
      ring_nf
    rw [h24]
    ring
  have hab_mod : (a * b) % q = 0 := by
    have h1 : (a * b + 1) % q = 1 := by rw [hab]; exact h1024p
    rw [Nat.add_mod, Nat.mod_eq_of_lt hq1] at h1
    have hlt := Nat.mod_lt (a * b) (by omega : 0 < q)
    by_cases h0 : (a * b) % q + 1 < q
    · rw [Nat.mod_eq_of_lt h0] at h1; omega
    · have : (a * b) % q + 1 = q := by omega
      rw [this, Nat.mod_self] at h1; omega
  have hq_dvd : q ∣ a * b := Nat.dvd_of_mod_eq_zero hab_mod
  have ha_gt : q < a := by omega
  have hb_gt : q < b := by omega
  have hca : a.Coprime q :=
    hm.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) ha_gt)
  have hcb : b.Coprime q :=
    hpl.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hb_gt)
  have hcab : (a * b).Coprime q := hca.mul_left hcb
  have hq1' : q ∣ 1 := by
    rw [← hcab.gcd_eq_one]
    exact Nat.dvd_gcd hq_dvd (dvd_refl q)
  exact absurd (Nat.le_of_dvd (by omega) hq1') (by omega)

theorem OMA.solution : OMA.R_oeis_a387197_R1_H2_R1_H1_R1.H1 := by
  intro j hj5 ⟨c, hc, hmod⟩ hm
  have hmem : c ∈ witnesses.map (fun e => (e.1, e.2.1)) := hc
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨M, s, q⟩, he, rfl⟩
  have hchk : checkEntry (M, s, q) = true := List.all_eq_true.mp witnesses_ok _ he
  exact not_both_prime_of_witness j M s q hj5 hmod hchk hm
