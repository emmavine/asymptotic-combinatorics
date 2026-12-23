module

public import MatchingPositivity.Model

/-! # Connected graphs, without prescribed parts -/

@[expose] public section


open Finset Filter Topology

namespace MatchingPositivity

variable {n d : ℕ}

/-! ### Connectivity -/

/-- a permutation maps a given set to a given set -/
lemma avg_map_eq {S T : Finset (Pt n d)} (h : #S = #T) :
    avg (n := n) (d := d) (fun π => if S.map π.toEmbedding = T then 1 else 0) =
      1 / ((n * d).choose #S : ℝ) := by
  have key := sum_orb (Ω := Pt n d) (κ := Empty) #S ∅ (fun x => if x.1 = S then 1 else 0)
    (fun x => if x.1 = T then 1 else 0)
  let j : Finset (Pt n d) ↪ Finset (Pt n d) × (Empty → Pt n d) :=
    ⟨fun S => (S, Empty.elim), by intro a b h; exact congrArg Prod.fst h⟩
  have hj : ∀ S, j S = (S, Empty.elim) := fun S => rfl
  have ho : ∀ i, orb (κ := Empty) (Pt n d) i ∅ = (slice (Pt n d) i).map j := by
    intro i; ext ⟨A, f⟩
    simp only [orb, mem_filter, mem_univ, true_and, Finset.mem_map, mem_powersetCard, subset_univ,
      hj, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨A, h.1, rfl, Subsingleton.elim _ _⟩
    · rintro ⟨B, hB, rfl, -⟩; exact ⟨hB, fun a => a.elim, fun k => k.elim⟩
  rw [ho] at key
  simp only [sum_map, hj, act, card_map, card_powersetCard, card_univ,
    card_Pt] at key
  rw [sum_ite_eq' , sum_ite_eq', if_pos (by simp), if_pos (by simp [h])] at key
  have e : ∀ π : Equiv.Perm (Pt n d), ∑ x ∈ slice (Pt n d) #S,
      (if x = S then (1 : ℝ) else 0) * (if x.map π.toEmbedding = T then 1 else 0) =
      if S.map π.toEmbedding = T then 1 else 0 := by
    intro π
    rw [sum_eq_single S]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (by simp) h
  rw [sum_congr rfl fun π _ => e π] at key
  have : ((n * d).factorial : ℝ) ≠ 0 := by positivity
  rw [avg, key, mul_one, mul_div_cancel_left₀ _ this]

lemma choose_two_le {n a : ℕ} (h2 : 2 ≤ a) (ha : a + 2 ≤ n) : n.choose 2 ≤ n.choose a := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge a 3 with h | h
    · obtain rfl : a = 2 := by omega
      exact le_rfl
    rcases Nat.lt_or_ge n (a + 2) with h' | h'
    · have : n + 1 = a + 2 := by omega
      rw [this, ← Nat.choose_symm (show 2 ≤ a + 2 by omega), Nat.add_sub_cancel]
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      have e2 : (n + 1).choose 2 = n + n.choose 2 := by
        rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
      have e3 : (n + 1).choose (b + 1) = n.choose b + n.choose (b + 1) := Nat.choose_succ_succ n b
      have h1 := ih (a := b) (by omega) (by omega)
      have h3 := ih (a := b + 1) (by omega) (by omega)
      have h4 : n ≤ n.choose 2 := by
        rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
        exact Nat.mul_le_mul_left _ (by omega)
      omega

lemma choose_pow_le (n a d : ℕ) : n.choose a ^ d ≤ (n * d).choose (a * d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.mul_succ, Nat.mul_succ, Nat.add_choose_eq]
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    exact single_le_sum (f := fun x : ℕ × ℕ => (n * d).choose x.1 * n.choose x.2)
      (fun _ _ => Nat.zero_le _) (mem_antidiagonal.2 rfl : (a * d, a) ∈ antidiagonal (a * d + a))

lemma sum_inv_choose (n : ℕ) (hn : 4 ≤ n) :
    ∑ a ∈ Ico 1 n, 1 / (n.choose a : ℝ) ≤ 4 / ((n : ℝ) - 1) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ∀ a ∈ Ico 1 n, 1 / (n.choose a : ℝ) ≤
      (if a = 1 then 1 / (n : ℝ) else 0) + (if a = n - 1 then 1 / (n : ℝ) else 0) +
        2 / (n * (n - 1)) := by
    intro a ha
    obtain ⟨a1, a2⟩ := mem_Ico.1 ha
    have p : (0 : ℝ) ≤ 2 / (n * (n - 1)) := div_nonneg (by norm_num) (by nlinarith)
    have q : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    by_cases h : a = 1
    · subst h; rw [Nat.choose_one_right, if_pos rfl]; split_ifs <;> linarith
    by_cases h' : a = n - 1
    · rw [h', Nat.choose_symm (show 1 ≤ n by omega), Nat.choose_one_right, if_pos rfl]
      split_ifs <;> linarith
    · rw [if_neg h, if_neg h', zero_add, zero_add]
      have h3 := choose_two_le (n := n) (a := a) (by omega) (by omega)
      have h4 : ((n : ℝ) * (n - 1)) / 2 ≤ n.choose a := by
        rw [← Nat.cast_choose_two]; exact_mod_cast h3
      have h5 : (0 : ℝ) < n * (n - 1) / 2 := by nlinarith
      calc _ ≤ 1 / ((n : ℝ) * (n - 1) / 2) := one_div_le_one_div_of_le h5 h4
        _ = _ := by rw [one_div_div]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_Ico.2 ⟨le_rfl, by omega⟩),
    if_pos (mem_Ico.2 ⟨by omega, by omega⟩), sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ n)]
  have h6 : (0 : ℝ) < n := by linarith
  have h7 : (0 : ℝ) < n - 1 := by linarith
  have h8 : ((n : ℝ) - (1 : ℕ)) * (2 / (n * (n - 1))) = 2 / n := by push_cast; field_simp
  rw [h8, show 1 / (n : ℝ) + 1 / n + 2 / n = 4 / n by ring]
  exact div_le_div_of_nonneg_left (by norm_num) h7 (by linarith)

/-- the half-edges of a set of vertices -/
def blk (A : Finset (Fin n)) : Finset (Pt n d) := A ×ˢ univ

/-- a configuration whose graph is not connected has a proper invariant part -/
lemma exists_split (hd : 0 < d) (hn : 0 < n) {π : Equiv.Perm (Pt n d)}
    (h : ¬ (Gr π).Connected) : ∃ a ∈ Ico 1 n, ∃ A ∈ powersetCard a (univ : Finset (Fin n)),
      ∃ B ∈ powersetCard a (univ : Finset (Fin n)), (blk A).map π.toEmbedding = blk B := by
  classical
  have hne : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  have hp : ¬ (Gr π).Preconnected := fun h' => h ((SimpleGraph.connected_iff _).2 ⟨h', hne⟩)
  unfold SimpleGraph.Preconnected at hp
  push Not at hp
  obtain ⟨x, y, hxy⟩ := hp
  set A : Finset (Fin n) := univ.filter fun u => (Gr π).Reachable x (Sum.inl u) with hA
  set B : Finset (Fin n) := univ.filter fun w => (Gr π).Reachable x (Sum.inr w) with hB
  have hadj : ∀ z : Pt n d, (Gr π).Adj (Sum.inl z.1) (Sum.inr (π z).1) := fun z => ⟨z.2, rfl⟩
  have key : ∀ z : Pt n d, z.1 ∈ A ↔ (π z).1 ∈ B := by
    intro z
    simp only [hA, hB, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.trans (hadj z).reachable, fun h => h.trans (hadj z).symm.reachable⟩
  have hmap : (blk A).map π.toEmbedding = blk B := by
    ext z
    rw [mem_map_equiv]
    simp only [blk, mem_product, mem_univ, and_true]
    rw [key]; simp
  have hcard : #A = #B := by
    have h1 := congrArg card hmap
    rw [card_map] at h1
    simp only [blk, card_product, card_univ, Fintype.card_fin] at h1
    exact Nat.eq_of_mul_eq_mul_right hd h1
  -- every vertex has a neighbour on the other side
  have hL : ∀ v : Fin n ⊕ Fin n, (∃ u, (Gr π).Reachable v (Sum.inl u)) := by
    rintro (u | w)
    · exact ⟨u, SimpleGraph.Reachable.refl _⟩
    · refine ⟨(π.symm (w, ⟨0, hd⟩)).1, ?_⟩
      have := (hadj (π.symm (w, ⟨0, hd⟩))).symm.reachable
      simpa using this
  have hA0 : 0 < #A := by
    obtain ⟨u, hu⟩ := hL x
    exact card_pos.2 ⟨u, mem_filter.2 ⟨mem_univ _, hu⟩⟩
  have hAn : #A < n := by
    obtain ⟨u, hu⟩ := hL y
    have hu' : u ∉ A := fun h' => hxy ((mem_filter.1 h').2.trans hu.symm)
    have := card_lt_univ_of_notMem hu'
    simpa using this
  exact ⟨#A, mem_Ico.2 ⟨hA0, hAn⟩, A, mem_powersetCard.2 ⟨subset_univ _, rfl⟩, B,
    mem_powersetCard.2 ⟨subset_univ _, hcard.symm⟩, hmap⟩

open Classical in
lemma disconnected_small (hd : 3 ≤ d) (hn : 4 ≤ n) :
    avg (n := n) (d := d) (fun π => if (Gr π).Connected then 0 else 1) ≤ 4 / ((n : ℝ) - 1) := by
  have hb : ∀ A : Finset (Fin n), #(blk (d := d) A) = #A * d := by intro A; simp [blk]
  calc _ ≤ avg (n := n) (d := d) (fun π => ∑ a ∈ Ico 1 n, ∑ A ∈ powersetCard a (univ : Finset (Fin n)),
        ∑ B ∈ powersetCard a (univ : Finset (Fin n)),
          if (blk A).map π.toEmbedding = blk B then (1 : ℝ) else 0) := by
        refine avg_mono fun π => ?_
        have h0 : ∀ a A, 0 ≤ ∑ B ∈ powersetCard a (univ : Finset (Fin n)),
          if (blk (d := d) A).map π.toEmbedding = blk B then (1 : ℝ) else 0 :=
          fun a A => sum_nonneg fun _ _ => by split_ifs <;> norm_num
        split_ifs with h
        · exact sum_nonneg fun a _ => sum_nonneg fun A _ => h0 a A
        · obtain ⟨a, ha, A, hA, B, hB, hAB⟩ := exists_split (by omega) (by omega) h
          refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun A _ => h0 a A) ha)
          refine le_trans ?_ (single_le_sum (fun A _ => h0 a A) hA)
          refine le_trans ?_ (single_le_sum (f := fun B =>
            if (blk (d := d) A).map π.toEmbedding = blk B then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hB)
          simp [hAB]
    _ = ∑ a ∈ Ico 1 n, (n.choose a : ℝ) ^ 2 / (n * d).choose (a * d) := by
        rw [avg_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [avg_sum, sum_congr rfl (g := fun _ => (n.choose a : ℝ) * (1 / (n * d).choose (a * d)))]
        · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        · intro A hA
          have hA := (mem_powersetCard.1 hA).2
          rw [avg_sum, sum_congr rfl (g := fun _ => 1 / ((n * d).choose (a * d) : ℝ))]
          · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
          · intro B hB
            have hB := (mem_powersetCard.1 hB).2
            rw [avg_map_eq (by rw [hb, hb, hA, hB]), hb, hA]
    _ ≤ ∑ a ∈ Ico 1 n, 1 / (n.choose a : ℝ) := by
        refine sum_le_sum fun a ha => ?_
        have h1 : 1 ≤ n.choose a := Nat.choose_pos (mem_Ico.1 ha).2.le
        have h2 : n.choose a ^ 3 ≤ (n * d).choose (a * d) :=
          (Nat.pow_le_pow_right h1 hd).trans (choose_pow_le n a d)
        have h1' : (0 : ℝ) < n.choose a := by exact_mod_cast h1
        have h2' : (n.choose a : ℝ) ^ 3 ≤ (n * d).choose (a * d) := by exact_mod_cast h2
        rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h2') h1']
        calc _ = (n.choose a : ℝ) ^ 3 := by ring
          _ ≤ _ := by rw [one_mul]; exact h2'
    _ ≤ _ := sum_inv_choose n hn

/-! ### Isomorphism invariance -/

section iso
variable {V V' : Type*} [Fintype V] [Fintype V']

lemma matchingNumber_iso_le {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (i : ℕ) :
    matchingNumber G i ≤ matchingNumber G' i := by
  classical
  let f : Sym2 V ↪ Sym2 V' := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  unfold matchingNumber
  refine Set.ncard_le_ncard_of_injOn (fun M => M.map f) ?_ (fun a _ b _ h => map_injective f h)
    (Set.toFinite _)
  rintro M ⟨h1, h2, h3⟩
  refine ⟨?_, by rw [card_map, h2], ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    have := h1 y hy
    induction y using Sym2.ind with
    | _ a b => exact (e.map_adj_iff).2 this
  · intro x hx y hy hxy v hvx hvy
    obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 hvx
    obtain ⟨b, hb, hab⟩ := Sym2.mem_map.1 hvy
    have := e.injective hab; subst this
    exact h3 x hx' y hy' (fun h => hxy (by rw [h])) b ha hb

lemma matchingNumber_iso {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (i : ℕ) :
    matchingNumber G i = matchingNumber G' i :=
  le_antisymm (matchingNumber_iso_le e i) (matchingNumber_iso_le e.symm i)

lemma logRatio_iso {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (d : ℕ) :
    logRatio G d = logRatio G' d := by
  have hc : Fintype.card V = Fintype.card V' := Fintype.card_congr e.toEquiv
  have ht : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph V') := ⟨e.toEquiv, by simp⟩
  funext i
  rw [logRatio, logRatio, matchingNumber_iso e, matchingNumber_iso ht, hc]

lemma GraphPositive_iso {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') (d : ℕ) :
    GraphPositive G d ↔ GraphPositive G' d := by
  have hc : Fintype.card V = Fintype.card V' := Fintype.card_congr e.toEquiv
  simp only [GraphPositive, logRatio_iso e, matchingNumber_iso e, hc]

end iso

/-! ### Forgetting the parts -/

/-- two proper two-colourings of a connected graph agree or are opposite -/
lemma colourings {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (c c' : V → Bool)
    (hc : ∀ x y, G.Adj x y → c x ≠ c y) (hc' : ∀ x y, G.Adj x y → c' x ≠ c' y) :
    (∀ x, c x = c' x) ∨ (∀ x, c x ≠ c' x) := by
  obtain ⟨x₀⟩ := hG.nonempty
  have h : ∀ x, (c x = c' x ↔ c x₀ = c' x₀) := by
    intro x
    obtain ⟨p⟩ := hG.preconnected x x₀
    induction p with
    | nil => exact Iff.rfl
    | cons hadj _ ih =>
      rename_i u v w _
      rw [← ih]
      have h1 := hc _ _ hadj
      have h2 := hc' _ _ hadj
      revert h1 h2
      cases c u <;> cases c v <;> cases c' u <;> cases c' v <;> simp
  by_cases h0 : c x₀ = c' x₀
  · exact Or.inl fun x => (h x).2 h0
  · exact Or.inr fun x hx => h0 ((h x).1 hx)

/-- the permutations of the vertices preserving the set of the two parts -/
def Pres (ψ : Equiv.Perm (Fin n ⊕ Fin n)) : Prop :=
  (∀ x, (ψ x).isLeft = x.isLeft) ∨ (∀ x, (ψ x).isLeft ≠ x.isLeft)

lemma le_cbg_iff {G : SimpleGraph (Fin n ⊕ Fin n)} : G ≤ completeBipartiteGraph (Fin n) (Fin n) ↔
    ∀ x y, G.Adj x y → x.isLeft ≠ y.isLeft := by
  constructor
  · intro h x y hxy
    have := h hxy
    rcases x with x | x <;> rcases y with y | y <;> simp_all
  · intro h x y hxy
    have := h x y hxy
    rcases x with x | x <;> rcases y with y | y <;> simp_all

lemma ncard_neighbor_iso {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G')
    (v : V) : (G'.neighborSet (e v)).ncard = (G.neighborSet v).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (e.mapNeighborSet v)).symm

/-- a bipartite regular graph is a relabelled graph with parts `Fin n` and `Fin n` -/
lemma exists_label (hd : 0 < d) {G : SimpleGraph (Fin (2 * n))} (hb : G.IsBipartite)
    (hr : ∀ v, (G.neighborSet v).ncard = d) :
    ∃ φ : Fin n ⊕ Fin n ≃ Fin (2 * n), G.comap φ ∈ biregular n d := by
  classical
  obtain ⟨c⟩ := hb
  let s : Finset (Fin (2 * n)) := univ.filter fun v => c v = 0
  let t : Finset (Fin (2 * n)) := univ.filter fun v => ¬ c v = 0
  have hst : #s + #t = 2 * n := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * n)))) (fun v => c v = 0)
    simpa using this
  have hdeg : ∀ v, G.degree v = d := by
    intro v
    rw [← hr v, ← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  have hbw : G.IsBipartiteWith (s : Set (Fin (2 * n))) t := by
    constructor
    · rw [Finset.disjoint_coe]; exact disjoint_filter_filter_not _ _ _
    · intro v w hvw
      have h1 := c.valid hvw
      simp only [s, t, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      have : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ ¬ b = 0) ∨ (¬ a = 0 ∧ b = 0) := by decide
      exact this _ _ h1
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq hbw
  simp only [hdeg, sum_const, smul_eq_mul] at hsum
  have hs : #s = n := by have := Nat.eq_of_mul_eq_mul_right hd hsum; omega
  have ht : #t = n := by omega
  have e1 : Fin n ≃ {v // c v = 0} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_subtype]; exact hs.symm)
  have e2 : Fin n ≃ {v // ¬ c v = 0} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_subtype]; exact ht.symm)
  let φ : Fin n ⊕ Fin n ≃ Fin (2 * n) := (Equiv.sumCongr e1 e2).trans (Equiv.sumCompl _)
  have hφ : ∀ x, (c (φ x) = 0 ↔ x.isLeft = true) := by
    rintro (x | x)
    · have : φ (Sum.inl x) = (e1 x).1 := rfl
      rw [this]; simp [(e1 x).2]
    · have : φ (Sum.inr x) = (e2 x).1 := rfl
      rw [this]; simp [(e2 x).2]
  refine ⟨φ, le_cbg_iff.2 fun x y hxy => ?_, fun v => ?_⟩
  · have h1 := c.valid hxy
    have hx := hφ x
    have hy := hφ y
    intro he
    rw [he, ← hy] at hx
    have : ∀ a b : Fin 2, a ≠ b → ¬ (a = 0 ↔ b = 0) := by decide
    exact this _ _ h1 hx
  · rw [← hr (φ v)]
    exact (ncard_neighbor_iso (SimpleGraph.Iso.comap φ G) v).symm

open Classical in
/-- Double counting: connected labelled graphs and connected graphs with given parts. -/
lemma card_labels (hd : 0 < d) (P : SimpleGraph (Fin n ⊕ Fin n) → Prop)
    (Q : SimpleGraph (Fin (2 * n)) → Prop)
    (hPQ : ∀ (G : SimpleGraph (Fin (2 * n))) (φ : Fin n ⊕ Fin n ≃ Fin (2 * n)),
      P (G.comap φ) ↔ Q G) :
    #{G : SimpleGraph (Fin (2 * n)) | G ∈ connectedBipartiteRegular n d ∧ Q G} *
        #{ψ : Equiv.Perm (Fin n ⊕ Fin n) | Pres ψ} =
      #{H : SimpleGraph (Fin n ⊕ Fin n) | (H ∈ biregular n d ∧ H.Connected) ∧ P H} *
        Fintype.card (Fin n ⊕ Fin n ≃ Fin (2 * n)) := by
  set X : Finset (SimpleGraph (Fin (2 * n)) × (Fin n ⊕ Fin n ≃ Fin (2 * n))) :=
    univ.filter fun x => (x.1 ∈ connectedBipartiteRegular n d ∧ Q x.1) ∧
      x.1.comap x.2 ∈ biregular n d with hX
  have conn : ∀ (G : SimpleGraph (Fin (2 * n))) (φ : Fin n ⊕ Fin n ≃ Fin (2 * n)),
      (G.comap φ).Connected ↔ G.Connected := fun G φ => (SimpleGraph.Iso.comap φ G).connected_iff
  -- by graphs
  have h1 : #X = #{G : SimpleGraph (Fin (2 * n)) | G ∈ connectedBipartiteRegular n d ∧ Q G} *
      #{ψ : Equiv.Perm (Fin n ⊕ Fin n) | Pres ψ} := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := univ.filter fun G => G ∈ connectedBipartiteRegular n d ∧ Q G)]
    · refine sum_const_nat fun G hG => ?_
      obtain ⟨hG1, hG2⟩ := (mem_filter.1 hG).2
      obtain ⟨φ₀, hφ₀⟩ := exists_label hd hG1.2.1 hG1.2.2
      refine card_bij' (fun x _ => x.2.trans φ₀.symm) (fun ψ _ => (G, ψ.trans φ₀)) ?_ ?_ ?_ ?_
      · rintro ⟨G', φ⟩ hx
        simp only [hX, mem_filter, mem_univ, true_and] at hx ⊢
        obtain ⟨⟨-, h3⟩, rfl⟩ := hx
        have h4 := le_cbg_iff.1 h3.1
        have h5 := le_cbg_iff.1 hφ₀.1
        rcases colourings hG1.1 (fun v => (φ.symm v).isLeft) (fun v => (φ₀.symm v).isLeft)
          (fun x y hxy => h4 _ _ (by simpa using hxy))
          (fun x y hxy => h5 _ _ (by simpa using hxy)) with h | h
        · left; intro x; have := h (φ x); simpa using this.symm
        · right; intro x; have := h (φ x)
          rw [Equiv.symm_apply_apply] at this; exact fun h' => this h'.symm
      · intro ψ hψ
        simp only [hX, mem_filter, mem_univ, true_and, and_true] at hψ ⊢
        refine ⟨⟨hG1, hG2⟩, le_cbg_iff.2 fun x y hxy => ?_, fun v => ?_⟩
        · have h5 := le_cbg_iff.1 hφ₀.1 (ψ x) (ψ y) hxy
          rcases hψ with h | h
          · rwa [h, h] at h5
          · have hx := h x; have hy := h y
            revert h5 hx hy
            cases (ψ x).isLeft <;> cases (ψ y).isLeft <;> cases x.isLeft <;> cases y.isLeft <;> simp
        · rw [← hG1.2.2 ((ψ.trans φ₀) v)]
          exact (ncard_neighbor_iso (SimpleGraph.Iso.comap (ψ.trans φ₀) G) v).symm
      · rintro ⟨G', φ⟩ hx
        have := (mem_filter.1 hx).2
        simp only at this; subst this
        ext <;> simp
      · intro ψ _; ext; simp
    · intro x hx
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hx)).2.1⟩)
  -- by labellings
  have h2 : #X = #{H : SimpleGraph (Fin n ⊕ Fin n) | (H ∈ biregular n d ∧ H.Connected) ∧ P H} *
      Fintype.card (Fin n ⊕ Fin n ≃ Fin (2 * n)) := by
    rw [← card_univ, ← card_product]
    refine card_bij' (fun x _ => (x.1.comap x.2, x.2)) (fun y _ => (y.1.comap y.2.symm, y.2)) ?_ ?_ ?_ ?_
    · rintro ⟨G, φ⟩ hx
      simp only [hX, mem_filter, mem_univ, true_and, mem_product, and_true] at hx ⊢
      exact ⟨⟨hx.2, (conn G φ).2 hx.1.1.1⟩, (hPQ G φ).2 hx.1.2⟩
    · rintro ⟨H, φ⟩ hy
      simp only [hX, mem_filter, mem_univ, true_and, mem_product, and_true] at hy ⊢
      obtain ⟨⟨h3, h4⟩, h5⟩ := hy
      have hback : (H.comap φ.symm).comap φ = H := by
        rw [SimpleGraph.comap_comap]; ext x y; simp
      refine ⟨⟨⟨?_, ?_, fun v => ?_⟩, ?_⟩, ?_⟩
      · rw [← conn _ φ, hback]; exact h4
      · refine ⟨SimpleGraph.Coloring.mk (fun v => if (φ.symm v).isLeft then 0 else 1) ?_⟩
        intro v w hvw
        have := le_cbg_iff.1 h3.1 _ _ hvw
        revert this
        cases (φ.symm v).isLeft <;> cases (φ.symm w).isLeft <;> simp
      · rw [← h3.2 (φ.symm v)]
        exact (ncard_neighbor_iso (SimpleGraph.Iso.comap φ.symm H) v).symm
      · rw [← hPQ _ φ, hback]; exact h5
      · rw [hback]; exact h3
    · rintro ⟨G, φ⟩ _
      refine Prod.ext ?_ rfl
      dsimp only
      rw [SimpleGraph.comap_comap]; ext x y; simp
    · rintro ⟨H, φ⟩ _
      refine Prod.ext ?_ rfl
      dsimp only
      rw [SimpleGraph.comap_comap]; ext x y; simp
  rw [← h1, h2]

open Classical in
/-- at least half of the graphs with given parts are connected, and there are some -/
theorem most_connected (hd : 3 ≤ d) : ∀ᶠ n : ℕ in atTop, 0 < (biregular n d).ncard ∧
    ((biregular n d).ncard : ℝ) / 2 ≤
      #{H : SimpleGraph (Fin n ⊕ Fin n) | (H ∈ biregular n d ∧ H.Connected) ∧ True} := by
  obtain ⟨c, hc, hsimple⟩ := simple_lower hd
  have hlim : Tendsto (fun n : ℕ => 4 / ((n : ℝ) - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact h1.const_div_atTop 4
  filter_upwards [hsimple, eventually_ge_atTop 4, hlim.eventually_lt_const
    (show 0 < c / 2 by positivity)] with n h1 hn h2
  have h3 := (disconnected_small hd hn).trans h2.le
  set F := (n * d).factorial
  have hF0 : (0 : ℝ) < F := by positivity
  set T := (d.factorial ^ n) ^ 2 with hT
  have hT0 : (0 : ℝ) < T := by positivity
  have c1 := card_through (n := n) (d := d) (fun _ => True)
  have c2 := card_through (n := n) (d := d) (fun G => ¬ G.Connected)
  have e0 : {G ∈ biregular n d | True} = biregular n d := by ext; simp
  rw [e0] at c1
  have a1 : avg (n := n) (d := d) (fun π => if Simple π then 1 else 0) =
      (biregular n d).ncard * T / F := by
    rw [avg, sum_boole]
    congr 1
    simp only [and_true] at c1
    exact_mod_cast c1
  have a2 : ({G ∈ biregular n d | ¬ G.Connected}.ncard : ℝ) * T / F ≤ c / 2 := by
    refine le_trans ?_ h3
    have : ({G ∈ biregular n d | ¬ G.Connected}.ncard : ℝ) * T =
        ∑ π : Equiv.Perm (Pt n d), if Simple π ∧ ¬ (Gr π).Connected then (1 : ℝ) else 0 := by
      rw [sum_boole, ← Nat.cast_mul, hT, ← c2]; congr!
    rw [this, avg]
    refine div_le_div_of_nonneg_right (sum_le_sum fun π _ => ?_) hF0.le
    by_cases h : (Gr π).Connected
    · simp [h]
    · simp only [h, not_false_eq_true, and_true, if_false]; split_ifs <;> norm_num
  rw [a1] at h1
  have hpos : 0 < (biregular n d).ncard := by
    rcases Nat.eq_zero_or_pos (biregular n d).ncard with h | h
    · rw [h] at h1; simp at h1; linarith
    · exact h
  refine ⟨hpos, ?_⟩
  have h4 : ({G ∈ biregular n d | ¬ G.Connected}.ncard : ℝ) ≤ (biregular n d).ncard / 2 := by
    refine le_of_mul_le_mul_right (a := (T : ℝ) / F) ?_ (by positivity)
    calc _ = ({G ∈ biregular n d | ¬ G.Connected}.ncard : ℝ) * T / F := by ring
      _ ≤ c / 2 := a2
      _ ≤ ((biregular n d).ncard * T / F) / 2 := by linarith
      _ = _ := by ring
  have h5 : (biregular n d).ncard = #{H : SimpleGraph (Fin n ⊕ Fin n) |
      (H ∈ biregular n d ∧ H.Connected) ∧ True} + {G ∈ biregular n d | ¬ G.Connected}.ncard := by
    have b1 : (biregular n d).ncard = #{H : SimpleGraph (Fin n ⊕ Fin n) | H ∈ biregular n d} := by
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp
    have b2 : {G ∈ biregular n d | ¬ G.Connected}.ncard =
        #{H : SimpleGraph (Fin n ⊕ Fin n) | H ∈ biregular n d ∧ ¬ H.Connected} := by
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp
    rw [b1, b2, ← card_filter_add_card_filter_not (fun H => H.Connected), filter_filter,
      filter_filter]
    simp only [and_true]
  have h6 : ((biregular n d).ncard : ℝ) = #{H : SimpleGraph (Fin n ⊕ Fin n) |
      (H ∈ biregular n d ∧ H.Connected) ∧ True} + {G ∈ biregular n d | ¬ G.Connected}.ncard := by
    exact_mod_cast h5
  linarith

open Classical in
/-- Transfer from given parts to connected graphs without prescribed parts. -/
theorem connected_transfer (hd : 3 ≤ d) (P : ∀ n, SimpleGraph (Fin n ⊕ Fin n) → Prop)
    (Q : ∀ n, SimpleGraph (Fin (2 * n)) → Prop)
    (hPQ : ∀ n (G : SimpleGraph (Fin (2 * n))) (φ : Fin n ⊕ Fin n ≃ Fin (2 * n)),
      P n (G.comap φ) ↔ Q n G)
    (h : Tendsto (fun n : ℕ => ({G ∈ biregular n d | ¬ P n G}.ncard : ℝ) / (biregular n d).ncard)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ({G ∈ connectedBipartiteRegular n d | ¬ Q n G}.ncard : ℝ) /
      (connectedBipartiteRegular n d).ncard) atTop (𝓝 0) := by
  have hconn := most_connected hd
  have hmain := h.const_mul 2
  rw [mul_zero] at hmain
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hmain
  filter_upwards [hconn] with n hn
  obtain ⟨-, hn⟩ := hn
  -- compare the two frequencies
  have k1 := card_labels (n := n) (d := d) (by omega) (fun H => ¬ P n H)
    (fun G => ¬ Q n G) fun G φ => not_congr (hPQ n G φ)
  have k2 := card_labels (n := n) (d := d) (by omega) (fun _ => True) (fun _ => True)
    fun _ _ => Iff.rfl
  have s1 : {G ∈ connectedBipartiteRegular n d | ¬ Q n G}.ncard =
      #{G : SimpleGraph (Fin (2 * n)) | G ∈ connectedBipartiteRegular n d ∧ ¬ Q n G} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  have s2 : (connectedBipartiteRegular n d).ncard =
      #{G : SimpleGraph (Fin (2 * n)) | G ∈ connectedBipartiteRegular n d ∧ True} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  have s3 : {G ∈ biregular n d | ¬ P n G}.ncard =
      #{G : SimpleGraph (Fin n ⊕ Fin n) | G ∈ biregular n d ∧ ¬ P n G} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  set N := #{ψ : Equiv.Perm (Fin n ⊕ Fin n) | Pres ψ} with hN
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := card_pos.2 ⟨Equiv.refl _, mem_filter.2 ⟨mem_univ _, Or.inl fun _ => rfl⟩⟩
    exact_mod_cast this
  set L := Fintype.card (Fin n ⊕ Fin n ≃ Fin (2 * n)) with hL
  have hL0 : (0 : ℝ) < L := by
    have e : Fin n ⊕ Fin n ≃ Fin (2 * n) := Fintype.equivOfCardEq (by simp; ring)
    have : 0 < L := Fintype.card_pos_iff.2 ⟨e⟩
    exact_mod_cast this
  rw [s1, s2]
  set b1 := #{G : SimpleGraph (Fin (2 * n)) | G ∈ connectedBipartiteRegular n d ∧ ¬ Q n G}
  set b2 := #{G : SimpleGraph (Fin (2 * n)) | G ∈ connectedBipartiteRegular n d ∧ True}
  set b3 := #{H : SimpleGraph (Fin n ⊕ Fin n) | (H ∈ biregular n d ∧ H.Connected) ∧ ¬ P n H}
  set b4 := #{H : SimpleGraph (Fin n ⊕ Fin n) | (H ∈ biregular n d ∧ H.Connected) ∧ True}
  have k1n : b1 * N = b3 * L := by convert k1
  have k2n : b2 * N = b4 * L := by convert k2
  have k1' : (b1 : ℝ) * N = b3 * L := by exact_mod_cast k1n
  have k2' : (b2 : ℝ) * N = b4 * L := by exact_mod_cast k2n
  have r : (b1 : ℝ) / b2 = b3 / b4 := by
    rw [← mul_div_mul_right (b1 : ℝ) b2 hN0.ne', k1', k2', mul_div_mul_right _ _ hL0.ne']
  have h7 : (b3 : ℝ) ≤ {G ∈ biregular n d | ¬ P n G}.ncard := by
    rw [s3]
    have : b3 ≤ #{G : SimpleGraph (Fin n ⊕ Fin n) | G ∈ biregular n d ∧ ¬ P n G} :=
      card_le_card fun G hG => by
        simp only [mem_filter, mem_univ, true_and] at hG ⊢; exact ⟨hG.1.1, hG.2⟩
    exact_mod_cast this
  rw [r]
  set A := (({G ∈ biregular n d | ¬ P n G}.ncard : ℕ) : ℝ)
  set M := (((biregular n d).ncard : ℕ) : ℝ)
  rcases Nat.eq_zero_or_pos (biregular n d).ncard with h0 | h0
  · have hb3 : (b3 : ℝ) = 0 := by
      have : A ≤ M := by
        have hsub : {G ∈ biregular n d | ¬ P n G} ⊆ biregular n d := fun G hG => hG.1
        exact Nat.cast_le.2 (Set.ncard_le_ncard hsub (Set.toFinite _))
      have hM : M = 0 := by simp only [M, h0, Nat.cast_zero]
      have : (0 : ℝ) ≤ b3 := by positivity
      linarith
    rw [hb3, zero_div]; positivity
  · have hM : (0 : ℝ) < M := by simp only [M]; exact_mod_cast h0
    have hb4 : (0 : ℝ) < b4 := by linarith
    have hA : 0 ≤ A := by positivity
    calc (b3 : ℝ) / b4 ≤ A / (M / 2) := by gcongr
      _ = 2 * (A / M) := by field_simp

end MatchingPositivity
