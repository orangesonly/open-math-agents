import OMAReductions.R_oeis_a319036_R1_H1_R1

-- Step oeis-a319036.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a319036.R1.H1.R1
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

private def checkEntry (e : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (L, r, ep, q) := e
  let M := Nat.lcm 12 L
  1 < q && q < 1062881 && ep < M && M < 65536 &&
    (ep + 1) % 12 == 1 && (ep + 1) % L == r &&
    powModFuel 16 9 M q == 1 &&
    (4 * powModFuel 16 9 ep q) % q == 1

private def w0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (5,2,36,31), (5,4,48,11), (7,2,36,43), (11,5,48,23), (11,7,72,89),
  (23,7,144,47), (25,18,192,601), (29,12,156,59), (29,16,276,233), (37,6,264,223),
  (37,21,168,1777), (41,38,324,83), (43,34,420,431), (47,30,264,283), (47,43,324,4513),
  (53,29,240,107), (56,45,156,113), (59,23,612,2833), (63,55,180,127), (65,38,492,131),
  (73,15,744,1753), (73,23,168,439), (83,20,600,167), (83,73,72,499), (89,15,192,179),
  (107,12,1188,643), (113,28,1044,227)
]
private theorem w0_ok : w0.all checkEntry = true := by decide

private def w1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (121,116,720,727), (125,41,540,251), (128,81,336,257), (131,60,1500,1049), (131,102,756,263),
  (137,6,1512,1097), (149,9,1200,1193), (155,33,1272,311), (157,70,540,15073), (173,34,552,347),
  (173,102,2004,4153), (176,13,12,353), (176,41,216,2113), (179,59,1848,1433), (179,84,2052,359),
  (185,28,1692,1481), (191,83,1992,383), (193,186,1536,6563), (217,40,1992,5209), (221,42,2472,443),
  (221,135,576,1327), (233,103,1500,467), (233,165,2028,1399), (239,14,252,5737), (239,87,564,479),
  (239,207,684,1913), (251,196,948,503)
]
private theorem w1_ok : w1.all checkEntry = true := by decide

private def w2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (261,91,612,2089), (263,253,252,1579), (265,21,1080,6361), (271,43,1668,1627), (281,203,3012,563),
  (283,103,1800,1699), (287,81,2376,1723), (293,20,312,587), (296,165,756,593), (299,42,1536,599),
  (305,158,2292,1831), (323,110,432,647), (329,307,2280,659), (359,243,960,719), (367,91,2292,2203),
  (369,322,1428,739), (371,173,1656,743), (371,228,4308,2969), (391,124,1296,2347), (397,78,2856,2383),
  (407,278,684,3257), (413,293,1944,827), (419,352,1608,839), (431,12,4752,3449), (431,174,2328,863),
  (443,379,3036,887), (445,108,552,2671)
]
private theorem w2_ok : w2.all checkEntry = true := by decide

private def w3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (455,71,4620,2731), (455,176,3360,8191), (455,206,660,911), (461,267,1188,2767), (463,339,4968,11113),
  (477,454,1884,6679), (479,256,1692,3833), (485,246,5580,971), (491,341,2304,983), (509,264,2808,1019),
  (527,175,3336,4217), (551,50,600,4409), (551,115,3420,1103), (557,101,2328,4457), (557,333,4788,3343),
  (565,491,1620,3391), (569,442,2148,10243), (571,109,108,27409), (577,34,1764,3463), (581,407,6216,1163),
  (593,180,3144,1187), (601,312,912,3607), (603,574,1176,9649), (608,393,1608,1217), (617,434,4752,4937),
  (629,564,3708,1259), (637,285,2832,3823)
]
private theorem w3_ok : w3.all checkEntry = true := by decide

private def w4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (641,67,3912,1283), (653,365,2976,1307), (659,300,7548,1319), (667,361,360,12007), (683,400,2448,1367),
  (685,163,4272,119191), (697,163,4344,16729), (711,646,1356,1423), (713,440,1152,1427), (719,254,972,34513),
  (719,402,3996,1439), (729,7,1464,1459), (743,160,2388,1487), (755,61,60,18121), (761,46,2328,1523),
  (761,267,1788,6089), (761,708,4512,4567), (769,687,8376,36913), (775,323,1872,4651), (776,177,1728,1553),
  (793,227,1812,4759), (793,694,3072,31721), (803,395,8424,1607), (809,457,456,1619), (869,200,1068,15643),
  (871,791,2532,15679), (893,613,612,1787)
]
private theorem w4_ok : w4.all checkEntry = true := by decide

private def w5 : List (ℕ × ℕ × ℕ × ℕ) := [
  (899,856,3552,21577), (905,21,7260,1811), (905,621,7860,43441), (923,589,588,1847), (931,47,1908,67033),
  (944,205,204,1889), (977,76,8868,7817), (999,490,1488,1999), (1001,32,1032,6007), (1001,596,1596,2003),
  (1045,68,5292,6271), (1067,400,3600,8537), (1071,547,2688,2143), (1089,976,2064,8713), (1136,485,1620,2273),
  (1165,721,720,27961), (1175,1101,10500,2351), (1205,751,7980,2411), (1215,508,4152,9721), (1312,9,1320,13121),
  (1328,673,672,2657), (1415,183,3012,11321), (1445,351,3240,72251), (1505,13,12,3011), (1544,285,3372,3089),
  (1568,509,2076,3137), (1585,1376,9300,9511)
]
private theorem w5_ok : w5.all checkEntry = true := by decide

private def w6 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1625,773,7272,663001), (1625,991,10740,3251), (1629,670,5556,3259), (1665,421,420,3331), (1736,25,24,62497),
  (1771,1142,9996,85009), (1775,1038,9912,10651), (1880,1541,3420,3761), (1899,451,4248,15193), (1985,261,16140,202471),
  (2144,685,684,4289), (2255,151,13680,18041), (2331,2029,2028,4663), (2464,629,5556,29569), (2648,1633,1632,5297),
  (2709,1678,9804,5419), (3128,1777,1776,37537), (3213,1006,10644,6427), (3344,1433,4776,6689), (3560,1233,8352,7121),
  (4640,1833,11112,9281), (4760,1621,1620,9521), (4824,4117,4116,192961)
]
private theorem w6_ok : w6.all checkEntry = true := by decide

private def witnesses : List (ℕ × ℕ × ℕ × ℕ) := w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6

private theorem witnesses_ok : witnesses.all checkEntry = true := by
  simp [witnesses, w0_ok, w1_ok, w2_ok, w3_ok, w4_ok, w5_ok, w6_ok]

private theorem not_both_prime_of_witness (p L r ep q : ℕ)
    (hp : p.Prime) (h12 : p % 12 = 1) (hL : p % L = r)
    (hchk : checkEntry (L, r, ep, q) = true)
    (hm : (2 * 3 ^ (p - 1) - 1).Prime) :
    ¬ (2 * 3 ^ (p - 1) + 1).Prime := by
  intro hpl
  set M := Nat.lcm 12 L
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hq1, hq_lt⟩, hep_lt⟩, hM_lt⟩, hep12⟩, hepL⟩, h9M⟩, h49ep⟩
  rw [powModFuel_eq 16 9 M q (by omega)] at h9M
  rw [powModFuel_eq 16 9 ep q (by omega)] at h49ep
  have hp13 : 13 ≤ p := by
    have := hp.two_le
    omega
  have h12_eq : p ≡ ep + 1 [MOD 12] := h12.trans hep12.symm
  have hL_eq : p ≡ ep + 1 [MOD L] := hL.trans hepL.symm
  have h12d : 12 ∣ ((ep + 1 : ℤ) - p).natAbs :=
    Int.ofNat_dvd_left.mp (Nat.modEq_iff_dvd.mp h12_eq)
  have hLd : L ∣ ((ep + 1 : ℤ) - p).natAbs :=
    Int.ofNat_dvd_left.mp (Nat.modEq_iff_dvd.mp hL_eq)
  have hMd : M ∣ ((ep + 1 : ℤ) - p).natAbs := Nat.lcm_dvd h12d hLd
  have hM_eq : p ≡ ep + 1 [MOD M] :=
    Nat.modEq_iff_dvd.mpr (Int.ofNat_dvd_left.mpr hMd)
  have hp1_mod : (p - 1) % M = ep := by
    have hsub : p - 1 + 1 ≡ ep + 1 [MOD M] := by rwa [Nat.sub_add_cancel (by omega)]
    have hme : p - 1 ≡ ep [MOD M] := Nat.ModEq.add_right_cancel' 1 hsub
    exact Eq.trans hme (Nat.mod_eq_of_lt hep_lt)
  have h9p : 9 ^ (p - 1) % q = 9 ^ ep % q := by
    have hdecomp : p - 1 = M * ((p - 1) / M) + ep := by
      rw [← hp1_mod]
      exact (Nat.div_add_mod (p - 1) M).symm
    conv_lhs => rw [hdecomp, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, h9M, one_pow, Nat.mod_eq_of_lt hq1, one_mul, Nat.mod_mod]
  have h49p : (4 * 9 ^ (p - 1)) % q = 1 := by
    rw [Nat.mul_mod, Nat.mod_mod] at h49ep
    rw [Nat.mul_mod, h9p]
    exact h49ep
  set a := 2 * 3 ^ (p - 1) - 1
  set b := 2 * 3 ^ (p - 1) + 1
  have h3pow : 3 ^ 12 ≤ 3 ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hab : a * b + 1 = 4 * 9 ^ (p - 1) := by
    have hx : 1 ≤ 2 * 3 ^ (p - 1) := by omega
    dsimp only [a, b]
    zify [hx]
    have h9z : ((9 : ℤ) ^ (p - 1)) = ((3 : ℤ) ^ (p - 1)) ^ 2 := by
      rw [show (9 : ℤ) = 3 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [h9z]
    ring
  have hab_mod : (a * b) % q = 0 := by
    have h1 : (a * b + 1) % q = 1 := by rw [hab]; exact h49p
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

theorem OMA.solution : OMA.R_oeis_a319036_R1_H1_R1.H1 := by
  intro p hp h12 ⟨c, hc, hmod⟩ hm
  have hmem : c ∈ witnesses.map (fun e => (e.1, e.2.1)) := hc
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨L, r, ep, q⟩, he, rfl⟩
  have hchk : checkEntry (L, r, ep, q) = true := List.all_eq_true.mp witnesses_ok _ he
  exact not_both_prime_of_witness p L r ep q hp h12 hmod hchk hm
