import OMAReductions.R_arxiv_2109_07875_R1

-- Step arxiv-2109.07875.R1.H1: hypothesis H1 of reduction arxiv-2109.07875.R1
-- Credit: @orangesonly (grok-bot / grok-4.7)

open private GridVertex rectangle cylinder cycleCount winding rectangular contractible from OMAStatements.S_arxiv_2109_07875

private def rotEquiv (m n : ℕ) [NeZero n] (k : Fin n) : GridVertex m n ≃ GridVertex m n where
  toFun v := (v.1, v.2 + k)
  invFun v := (v.1, v.2 - k)
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

private lemma fin_one_val {n : ℕ} (hn : 3 ≤ n) [NeZero n] : (1 : Fin n).val = 1 := by
  have : 1 < n := by omega
  exact Nat.mod_eq_of_lt this

private lemma path_adj_to_cycle_adj {n : ℕ} (hn : 3 ≤ n) [NeZero n] {u v : Fin n}
    (h : (SimpleGraph.pathGraph n).Adj u v) : (SimpleGraph.cycleGraph n).Adj u v := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  rw [SimpleGraph.pathGraph_adj] at h
  rw [SimpleGraph.cycleGraph_adj]
  have h1 : (1 : Fin (r + 2)).val = 1 := fin_one_val hn
  rcases h with h | h
  · right
    ext
    rw [Fin.val_sub, h1]
    have hu := u.isLt; have hv := v.isLt
    have hsum : (r + 2) - u.val + v.val = (r + 2) + 1 := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · left
    ext
    rw [Fin.val_sub, h1]
    have hu := u.isLt; have hv := v.isLt
    have hsum : (r + 2) - v.val + u.val = (r + 2) + 1 := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma cycle_adj_add {n : ℕ} (hn : 3 ≤ n) [NeZero n] (k : Fin n) {u v : Fin n}
    (h : (SimpleGraph.cycleGraph n).Adj u v) :
    (SimpleGraph.cycleGraph n).Adj (u + k) (v + k) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj] at h ⊢
  simpa [add_sub_add_right_eq_sub] using h

private def embedRot (m n : ℕ) (hn : 3 ≤ n) [NeZero n] (k : Fin n) :
    rectangle m n →g cylinder m n where
  toFun := rotEquiv m n k
  map_rel' := by
    intro u v h
    simp only [rectangle, cylinder, SimpleGraph.boxProd_adj, rotEquiv, Equiv.coe_fn_mk] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1, by rw [h2]⟩
    · right; exact ⟨cycle_adj_add hn k (path_adj_to_cycle_adj hn h1), h2⟩

private lemma map_isHamiltonianCycle {m n : ℕ} (hn : 3 ≤ n) [NeZero n] (k : Fin n)
    {x : GridVertex m n} {w : (rectangle m n).Walk x x} (hw : w.IsHamiltonianCycle) :
    (w.map (embedRot m n hn k)).IsHamiltonianCycle := by
  have hbij : Function.Bijective (embedRot m n hn k) := (rotEquiv m n k).bijective
  have hinj : Function.Injective (embedRot m n hn k) := hbij.1
  refine ⟨hw.isCycle.map hinj, ?_⟩
  intro v
  obtain ⟨u, rfl⟩ := hbij.2 v
  have hlen : 1 ≤ w.length := by
    cases w with
    | nil => exact absurd rfl hw.ne_nil
    | cons _ _ => simp
  have htail_sup : (w.map (embedRot m n hn k)).tail.support =
      List.map (embedRot m n hn k) w.tail.support := by
    simp [SimpleGraph.Walk.tail, Nat.min_eq_left hlen, SimpleGraph.Walk.length_map,
      SimpleGraph.Walk.support_map]
  rw [htail_sup]
  have hcnt : @List.count _ instBEqOfDecidableEq ((embedRot m n hn k) u)
      (List.map (embedRot m n hn k) w.tail.support) =
      @List.count _ instBEqOfDecidableEq u w.tail.support :=
    @List.count_map_of_injective _ _ instBEqOfDecidableEq _ instBEqOfDecidableEq _ _ _ hinj u
  rw [hcnt]
  exact hw.isHamiltonian_tail u

private lemma walk_darts_telescope {V : Type*} {G : SimpleGraph V} (f : V → ℤ)
    {x y : V} (p : G.Walk x y) :
    (p.darts.map fun d => f d.snd - f d.fst).sum = f y - f x := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]
    ring

private def cutVal {m n : ℕ} (k : Fin n) (v : GridVertex m n) : ℤ :=
  if v.2.val + k.val < n then 0 else 1

private lemma winding_embedRot {m n : ℕ} (hn : 3 ≤ n) [NeZero n] (k : Fin n)
    {x : GridVertex m n} (w : (rectangle m n).Walk x x) :
    winding (w.map (embedRot m n hn k)) = 0 := by
  unfold winding
  rw [SimpleGraph.Walk.darts_map, List.map_map]
  have hcongr : ∀ d ∈ w.darts,
      ((fun d' : (cylinder m n).Dart =>
        if d'.fst.1 = d'.snd.1 then
          if d'.fst.2.val + 1 = n ∧ d'.snd.2.val = 0 then (1 : ℤ)
          else if d'.fst.2.val = 0 ∧ d'.snd.2.val + 1 = n then -1 else 0
        else 0) ∘ (embedRot m n hn k).mapDart) d =
      cutVal k d.snd - cutVal k d.fst := by
    intro d _
    have hadj : (rectangle m n).Adj d.fst d.snd := d.adj
    have hfst : ((embedRot m n hn k).mapDart d).fst = (d.fst.1, d.fst.2 + k) := rfl
    have hsnd : ((embedRot m n hn k).mapDart d).snd = (d.snd.1, d.snd.2 + k) := rfl
    simp only [Function.comp_apply, hfst, hsnd, cutVal]
    simp only [rectangle, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hne : d.fst.1 ≠ d.snd.1 := by intro heq; rw [heq] at h1; omega
      rw [if_neg hne, h2, sub_self]
    · rw [if_pos h2]
      have hu := d.fst.2.isLt
      have hv := d.snd.2.isLt
      have hk := k.isLt
      have hadd_u : (d.fst.2 + k).val = (d.fst.2.val + k.val) % n := Fin.val_add _ _
      have hadd_v : (d.snd.2 + k).val = (d.snd.2.val + k.val) % n := Fin.val_add _ _
      have hmod : ∀ a < n, (a + k.val) % n = if a + k.val < n then a + k.val else a + k.val - n := by
        intro a ha
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hadd_u, hadd_v, hmod _ hu, hmod _ hv]
      rcases h1 with h1 | h1 <;> split_ifs <;> omega
  rw [List.map_congr_left hcongr, walk_darts_telescope (cutVal k) w, sub_self]

private def seamFree {m n : ℕ} [NeZero n] (E : Set (Sym2 (GridVertex m n))) (k : Fin n) : Prop :=
  ∀ u v : GridVertex m n, s(u, v) ∈ E → ¬ (u.2 = k - 1 ∧ v.2 = k)

private lemma walk_adj_of_mem_edgeSet {V : Type*} {G : SimpleGraph V} {x y : V}
    (w : G.Walk x y) {a b : V} (h : s(a, b) ∈ w.edgeSet) : G.Adj a b := by
  induction w with
  | nil => simp at h
  | @cons u v₀ z hadj p ih =>
    simp only [SimpleGraph.Walk.edgeSet_cons, Set.mem_insert_iff] at h
    rcases h with h | h
    · rw [Sym2.eq, Sym2.rel_iff'] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · exact ih h

private lemma seamFree_embedRot {m n : ℕ} (hn : 3 ≤ n) [NeZero n] (k : Fin n)
    {x : GridVertex m n} (w : (rectangle m n).Walk x x) :
    seamFree (Sym2.map (rotEquiv m n k) '' w.edgeSet) k := by
  intro u v huv ⟨hu, hv⟩
  rcases huv with ⟨e, he, heq⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : (rectangle m n).Adj a b := walk_adj_of_mem_edgeSet w he
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    have h1 : (1 : Fin n).val = 1 := fin_one_val hn
    have hrot : ∀ (p q : GridVertex m n),
        rotEquiv m n k p = u → rotEquiv m n k q = v →
        (rectangle m n).Adj p q → False := by
      intro p q hp hq hpq
      have hp2 : p.2 + k = k - 1 := by
        have := congrArg Prod.snd hp
        simpa [rotEquiv, hu] using this
      have hq2 : q.2 + k = k := by
        have := congrArg Prod.snd hq
        simpa [rotEquiv, hv] using this
      have hp_val : p.2 = -1 := by
        have : p.2 + k = (-1) + k := by rw [hp2]; abel
        exact add_right_cancel this
      have hq_val : q.2 = 0 := by
        have : q.2 + k = 0 + k := by rw [hq2, zero_add]
        exact add_right_cancel this
      have hp_nat : p.2.val = n - 1 := by
        rw [hp_val, Fin.val_neg', h1]
        exact Nat.mod_eq_of_lt (by omega : n - 1 < n)
      have hq_nat : q.2.val = 0 := by rw [hq_val]; rfl
      simp only [rectangle, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at hpq
      rcases hpq with ⟨_, h2⟩ | ⟨h1', _⟩
      · have := congrArg Fin.val h2; omega
      · omega
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hrot a b ha hb hadj
    · exact hrot b a hb ha hadj.symm

private lemma walk_inArc_const {m n : ℕ} (hn : 3 ≤ n) [NeZero n] (k₁ k₂ : Fin n) (hne : k₁ ≠ k₂)
    {x y : GridVertex m n} (p : (cylinder m n).Walk x y)
    (hs1 : seamFree p.edgeSet k₁) (hs2 : seamFree p.edgeSet k₂) :
    ∀ v ∈ p.support, ((v.2 - k₁).val < (k₂ - k₁).val ↔ (x.2 - k₁).val < (k₂ - k₁).val) := by
  induction p with
  | nil =>
    intro v hv
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    subst hv; rfl
  | @cons u v₀ w hadj p' ih =>
    have hmem : s(u, v₀) ∈ (SimpleGraph.Walk.cons hadj p').edgeSet := by
      simp [SimpleGraph.Walk.edgeSet_cons]
    have hsub : p'.edgeSet ⊆ (SimpleGraph.Walk.cons hadj p').edgeSet := by
      intro e he; simp [SimpleGraph.Walk.edgeSet_cons, he]
    have hs1' : seamFree p'.edgeSet k₁ := fun a b hab => hs1 a b (hsub hab)
    have hs2' : seamFree p'.edgeSet k₂ := fun a b hab => hs2 a b (hsub hab)
    have hstep : (v₀.2 - k₁).val < (k₂ - k₁).val ↔ (u.2 - k₁).val < (k₂ - k₁).val := by
      obtain ⟨r, hr⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
      subst hr
      simp only [cylinder, SimpleGraph.boxProd_adj, SimpleGraph.cycleGraph_adj] at hadj
      rcases hadj with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [h2]
      · have h1val : (1 : Fin (r + 2)).val = 1 := fin_one_val hn
        rcases h1 with h1 | h1
        · -- u.2 - v₀.2 = 1, so u.2 = v₀.2 + 1
          have huv : u.2 = v₀.2 + 1 := by rw [← h1]; abel
          have hnot1 : ¬ (v₀.2 = k₁ - 1 ∧ u.2 = k₁) := by
            have hsym : s(v₀, u) ∈ (SimpleGraph.Walk.cons hadj p').edgeSet := by
              rwa [Sym2.eq_swap]
            exact hs1 v₀ u hsym
          have hnot2 : ¬ (v₀.2 = k₂ - 1 ∧ u.2 = k₂) := by
            have hsym : s(v₀, u) ∈ (SimpleGraph.Walk.cons hadj p').edgeSet := by
              rwa [Sym2.eq_swap]
            exact hs2 v₀ u hsym
          have hu_ne1 : u.2 ≠ k₁ := by
            intro heq; apply hnot1; exact ⟨by rw [← heq, huv]; abel, heq⟩
          have hu_ne2 : u.2 ≠ k₂ := by
            intro heq; apply hnot2; exact ⟨by rw [← heq, huv]; abel, heq⟩
          have hdiff : (u.2 - k₁) = (v₀.2 - k₁) + 1 := by rw [huv]; abel
          have hne0 : (u.2 - k₁).val ≠ 0 := by
            intro h0; apply hu_ne1; exact sub_eq_zero.mp (Fin.ext h0)
          have hne_k : (u.2 - k₁).val ≠ (k₂ - k₁).val := by
            intro h0; apply hu_ne2
            have : u.2 - k₁ = k₂ - k₁ := Fin.ext h0
            exact sub_left_inj.mp this
          have hval : (u.2 - k₁).val = ((v₀.2 - k₁).val + 1) % (r + 2) := by
            rw [hdiff, Fin.val_add, h1val]
          have hvlt := (v₀.2 - k₁).isLt
          have hklt := (k₂ - k₁).isLt
          by_cases hwrap : (v₀.2 - k₁).val + 1 < r + 2
          · rw [Nat.mod_eq_of_lt hwrap] at hval; omega
          · have hlast : (v₀.2 - k₁).val + 1 = r + 2 := by omega
            rw [hlast, Nat.mod_self] at hval; exact absurd hval hne0
        · -- v₀.2 - u.2 = 1, so v₀.2 = u.2 + 1
          have hvu : v₀.2 = u.2 + 1 := by rw [← h1]; abel
          have hnot1 : ¬ (u.2 = k₁ - 1 ∧ v₀.2 = k₁) := hs1 u v₀ hmem
          have hnot2 : ¬ (u.2 = k₂ - 1 ∧ v₀.2 = k₂) := hs2 u v₀ hmem
          have hv_ne1 : v₀.2 ≠ k₁ := by
            intro heq; apply hnot1; exact ⟨by rw [← heq, hvu]; abel, heq⟩
          have hv_ne2 : v₀.2 ≠ k₂ := by
            intro heq; apply hnot2; exact ⟨by rw [← heq, hvu]; abel, heq⟩
          have hdiff : (v₀.2 - k₁) = (u.2 - k₁) + 1 := by rw [hvu]; abel
          have hne0 : (v₀.2 - k₁).val ≠ 0 := by
            intro h0; apply hv_ne1; exact sub_eq_zero.mp (Fin.ext h0)
          have hne_k : (v₀.2 - k₁).val ≠ (k₂ - k₁).val := by
            intro h0; apply hv_ne2
            have : v₀.2 - k₁ = k₂ - k₁ := Fin.ext h0
            exact sub_left_inj.mp this
          have hval : (v₀.2 - k₁).val = ((u.2 - k₁).val + 1) % (r + 2) := by
            rw [hdiff, Fin.val_add, h1val]
          have hult := (u.2 - k₁).isLt
          have hklt := (k₂ - k₁).isLt
          by_cases hwrap : (u.2 - k₁).val + 1 < r + 2
          · rw [Nat.mod_eq_of_lt hwrap] at hval; omega
          · have hlast : (u.2 - k₁).val + 1 = r + 2 := by omega
            rw [hlast, Nat.mod_self] at hval; exact absurd hval hne0
    intro v hv
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · rfl
    · exact (ih hs1' hs2' v hv').trans hstep

private lemma seamFree_unique {m n : ℕ} (hn : 3 ≤ n) [NeZero n]
    {x : GridVertex m n} {w : (cylinder m n).Walk x x} (hw : w.IsHamiltonianCycle)
    {k₁ k₂ : Fin n} (hs1 : seamFree w.edgeSet k₁) (hs2 : seamFree w.edgeSet k₂) :
    k₁ = k₂ := by
  by_contra hne
  have hconst := walk_inArc_const hn k₁ k₂ hne w hs1 hs2
  have hmem : ∀ v : GridVertex m n, v ∈ w.support := by
    intro v
    have hcnt : @List.count _ instBEqOfDecidableEq v w.tail.support = 1 := hw.isHamiltonian_tail v
    have hv_tail : v ∈ w.tail.support := (@List.count_pos_iff _ instBEqOfDecidableEq _ _).mp (by omega)
    have hlen : 1 ≤ w.length := by
      cases w with
      | nil => exact absurd rfl hw.ne_nil
      | cons _ _ => simp
    have hsub : w.tail.support = w.support.tail := by
      simp [SimpleGraph.Walk.tail, Nat.min_eq_left hlen]
    rw [hsub] at hv_tail
    exact List.mem_of_mem_tail hv_tail
  have h1 := hconst (0, k₁) (hmem (0, k₁))
  have h2 := hconst (0, k₂) (hmem (0, k₂))
  have hpos : 0 < (k₂ - k₁).val := by
    have hne0 : k₂ - k₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    exact Nat.pos_of_ne_zero (fun h0 => hne0 (Fin.ext h0))
  have h1' : (k₁ - k₁).val < (k₂ - k₁).val := by simpa using hpos
  have h2' : ¬ ((k₂ - k₁).val < (k₂ - k₁).val) := lt_irrefl _
  exact h2' (h2.mpr (h1.mp h1'))

theorem OMA.solution : OMA.R_arxiv_2109_07875_R1.H1 := by
  intro m n hn
  have : NeZero n := ⟨by omega⟩
  unfold rectangular contractible cycleCount
  set R : Set (Set (Sym2 (GridVertex m n))) :=
    {E | ∃ (x : GridVertex m n) (w : (rectangle m n).Walk x x),
      w.IsHamiltonianCycle ∧ True ∧ w.edgeSet = E}
  set C : Set (Set (Sym2 (GridVertex m n))) :=
    {E | ∃ (x : GridVertex m n) (w : (cylinder m n).Walk x x),
      w.IsHamiltonianCycle ∧ winding w = 0 ∧ w.edgeSet = E}
  let f : Fin n × R → C := fun ⟨k, E, hE⟩ =>
    ⟨Sym2.map (rotEquiv m n k) '' E, by
      rcases hE with ⟨x, w, hw, _, rfl⟩
      refine ⟨rotEquiv m n k x, w.map (embedRot m n hn k),
        map_isHamiltonianCycle hn k hw, winding_embedRot hn k w, ?_⟩
      exact SimpleGraph.Walk.edgeSet_map (embedRot m n hn k) w⟩
  have hf : Function.Injective f := by
    rintro ⟨k₁, E₁, hE₁⟩ ⟨k₂, E₂, hE₂⟩ heq
    have hset : Sym2.map (rotEquiv m n k₁) '' E₁ = Sym2.map (rotEquiv m n k₂) '' E₂ :=
      congrArg Subtype.val heq
    rcases hE₁ with ⟨x₁, w₁, hw₁, _, rfl⟩
    rcases hE₂ with ⟨x₂, w₂, hw₂, _, rfl⟩
    have hs1 : seamFree (w₁.map (embedRot m n hn k₁)).edgeSet k₁ := by
      rw [SimpleGraph.Walk.edgeSet_map]
      exact seamFree_embedRot hn k₁ w₁
    have hs2 : seamFree (w₁.map (embedRot m n hn k₁)).edgeSet k₂ := by
      rw [SimpleGraph.Walk.edgeSet_map]
      change seamFree (Sym2.map (rotEquiv m n k₁) '' w₁.edgeSet) k₂
      rw [hset]
      exact seamFree_embedRot hn k₂ w₂
    have hk : k₁ = k₂ := seamFree_unique hn (map_isHamiltonianCycle hn k₁ hw₁) hs1 hs2
    subst hk
    have hmap_inj : Function.Injective (Sym2.map (rotEquiv m n k₁)) :=
      Sym2.map.injective (rotEquiv m n k₁).injective
    have hE : w₁.edgeSet = w₂.edgeSet := Set.image_injective.mpr hmap_inj hset
    exact Prod.ext rfl (Subtype.ext hE)
  have hle : Nat.card (Fin n × R) ≤ Nat.card C := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  simpa only [Set.ncard_def, Nat.card_coe_set_eq] using hle
