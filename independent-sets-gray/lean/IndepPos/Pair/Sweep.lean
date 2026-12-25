module

public import IndepPos.Pair.Basic
public import IndepPos.Cube

/-!
# Hamiltonian paths in products of edges and of paths with three vertices

The graph of the independent subsets of `K`, when every vertex of `K` has at most one neighbour in `K`, is such a product.
`ham_edge` : it has a Hamiltonian path through any given edge. `ham_double` : the product with one more edge has a
Hamiltonian path between the ends of a given edge of one of the two copies.
-/

@[expose] public section

namespace IndepPos

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Run through `M`, alternately in both directions, over the terms of `L`. -/
def sweep : List (Finset V) → List (Finset V) → List (Finset V)
  | _, [] => []
  | M, z :: L => M.map (fun u => symmDiff u z) ++ sweep M.reverse L

lemma mem_sweep {Y : Finset V} : ∀ (L M : List (Finset V)), Y ∈ sweep M L ↔ ∃ u ∈ M, ∃ z ∈ L, Y = symmDiff u z
  | [], M => by simp [sweep]
  | z :: L, M => by
    rw [sweep, List.mem_append, mem_sweep L M.reverse, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, z', hz', rfl⟩)
      · exact ⟨u, hu, z, by simp, rfl⟩
      · exact ⟨u, List.mem_reverse.1 hu, z', List.mem_cons_of_mem _ hz', rfl⟩
    · rintro ⟨u, hu, z', hz', rfl⟩
      rcases List.mem_cons.1 hz' with rfl | hz'
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨u, List.mem_reverse.2 hu, z', hz', rfl⟩

lemma sweep_head {M : List (Finset V)} (hM : M ≠ []) (z : Finset V) (L : List (Finset V)) :
    ∀ y ∈ (sweep M (z :: L)).head?, ∃ u ∈ M.head?, y = symmDiff u z := by
  intro y hy
  cases M with
  | nil => exact absurd rfl hM
  | cons a M =>
    simp only [sweep, List.map_cons, List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy ⊢
    exact ⟨a, rfl, hy.symm⟩

lemma sweep_chain : ∀ (L M : List (Finset V)), M ≠ [] → M.IsChain Step → L.IsChain Step → (sweep M L).IsChain Step
  | [], M, _, _, _ => by simp [sweep]
  | [z], M, _, hM, _ => by simpa [sweep] using chain_shift hM z
  | z :: z' :: L, M, h0, hM, hL => by
    rw [List.isChain_cons_cons] at hL
    have hr : M.reverse ≠ [] := by simpa using h0
    have hrc : M.reverse.IsChain Step := List.isChain_reverse.2 (hM.imp fun _ _ h => h.symm)
    rw [sweep]
    refine List.isChain_append.2 ⟨chain_shift hM z, sweep_chain (z' :: L) _ hr hrc hL.2, fun x hx y hy => ?_⟩
    obtain ⟨u, hu, rfl⟩ := sweep_head hr z' L y hy
    rw [List.head?_reverse] at hu
    rw [List.getLast?_map, hu, Option.map_some, Option.mem_def, Option.some.injEq] at hx
    rw [← hx, symmDiff_comm u z, symmDiff_comm u z']
    exact hL.1.shift u

lemma sweep_nodup : ∀ (L M : List (Finset V)), M.Nodup → L.Nodup →
    (∀ u ∈ M, ∀ u' ∈ M, ∀ z ∈ L, ∀ z' ∈ L, symmDiff u z = symmDiff u' z' → z = z') → (sweep M L).Nodup
  | [], M, _, _, _ => by simp [sweep]
  | z :: L, M, hM, hL, h => by
    obtain ⟨hz, hL'⟩ := List.nodup_cons.1 hL
    rw [sweep]
    refine List.nodup_append.2 ⟨hM.map (shift_injective z), sweep_nodup L _ (List.nodup_reverse.2 hM) hL'
      fun u hu u' hu' z1 hz1 z2 hz2 => h u (List.mem_reverse.1 hu) u' (List.mem_reverse.1 hu') z1
        (List.mem_cons_of_mem _ hz1) z2 (List.mem_cons_of_mem _ hz2), ?_⟩
    rintro a ha b hb rfl
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨u', hu', z', hz', e⟩ := (mem_sweep L _).1 hb
    have := h u hu u' (List.mem_reverse.1 hu') z (by simp) z' (List.mem_cons_of_mem _ hz') e
    rw [this] at hz; exact hz hz'

/-- Two consecutive terms of `M` are consecutive over each term of `L`, in one of the two orders. -/
lemma sweep_pair {z : Finset V} : ∀ (L M : List (Finset V)), z ∈ L → ∀ u u' : Finset V,
    (∃ m₁ m₂, M = m₁ ++ u :: u' :: m₂) → (∃ A B, sweep M L = A ++ symmDiff u z :: symmDiff u' z :: B) ∨
      ∃ A B, sweep M L = A ++ symmDiff u' z :: symmDiff u z :: B
  | [], _, h, _, _, _ => by simp at h
  | z' :: L, M, h, u, u', ⟨m₁, m₂, e⟩ => by
    rcases List.mem_cons.1 h with rfl | h
    · left
      refine ⟨m₁.map (fun u => symmDiff u z), m₂.map (fun u => symmDiff u z) ++ sweep M.reverse L, ?_⟩
      rw [sweep, e]; simp
    · have := sweep_pair L M.reverse h u' u ⟨m₂.reverse, m₁.reverse, by rw [e]; simp⟩
      rcases this with ⟨A, B, e'⟩ | ⟨A, B, e'⟩
      · right; exact ⟨M.map (fun u => symmDiff u z') ++ A, B, by rw [sweep, e', List.append_assoc]⟩
      · left; exact ⟨M.map (fun u => symmDiff u z') ++ A, B, by rw [sweep, e', List.append_assoc]⟩

variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- `L` lists the family `F` once, by single changes. -/
structure Lists (L : List (Finset V)) (F : Finset V → Prop) : Prop where
  nodup : L.Nodup
  mem : ∀ Y, Y ∈ L ↔ F Y
  chain : L.IsChain Step

lemma Lists.reverse {L : List (Finset V)} {F : Finset V → Prop} (h : Lists L F) : Lists L.reverse F :=
  ⟨List.nodup_reverse.2 h.nodup, fun Y => by rw [List.mem_reverse, h.mem],
    List.isChain_reverse.2 (h.chain.imp fun _ _ h => h.symm)⟩

/-- Component of `r` in `K`. -/
def cp (H : SimpleGraph V) [DecidableRel H.Adj] (K : Finset V) (r : V) : Finset V := insert r (K.filter fun x => H.Adj r x)

/-- Path of the component of `r`. -/
lemma factor {K : Finset V} (hK : ∀ r ∈ K, (K.filter fun x => H.Adj r x).card ≤ 1) {r : V} (hr : r ∈ K) :
    ∃ M : List (Finset V), Lists M (fun u => u ∈ sub H (cp H K r)) ∧ ∃ m₁ m₂, M = m₁ ++ ∅ :: {r} :: m₂ := by
  have hstep : ∀ a : V, Step ∅ {a} := fun a => ⟨a, by rw [tog_of_notMem (notMem_empty a)]; simp⟩
  rcases Nat.lt_or_ge (K.filter fun x => H.Adj r x).card 1 with h | h
  · have h0 : (K.filter fun x => H.Adj r x) = ∅ := card_eq_zero.1 (by omega)
    refine ⟨[∅, {r}], ⟨by simp, fun u => ?_, ?_⟩, [], [], rfl⟩
    · rw [cp, h0, insert_empty_eq, List.mem_cons, List.mem_singleton, mem_sub, subset_singleton_iff]
      constructor
      · intro hu; refine ⟨hu, fun a ha b hb => ?_⟩
        rcases hu with rfl | rfl
        · simp at ha
        · rw [mem_singleton.1 ha, mem_singleton.1 hb]; exact H.irrefl
      · exact fun hu => hu.1
    · exact List.isChain_cons_cons.2 ⟨hstep r, List.isChain_singleton _⟩
  · obtain ⟨r', hr'⟩ := card_eq_one.1 (le_antisymm (hK r hr) h)
    have hadj : H.Adj r r' := by
      have : r' ∈ K.filter fun x => H.Adj r x := by rw [hr']; exact mem_singleton_self _
      exact (mem_filter.1 this).2
    have hne := hadj.ne
    refine ⟨[{r'}, ∅, {r}], ⟨by simp [hne.symm], fun u => ?_, ?_⟩, [{r'}], [], rfl⟩
    · rw [cp, hr', List.mem_cons, List.mem_cons, List.mem_singleton, mem_sub]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨by simp, fun a ha b hb => by rw [mem_singleton.1 ha, mem_singleton.1 hb]; exact H.irrefl⟩
        · exact ⟨empty_subset _, fun a ha => by simp at ha⟩
        · exact ⟨by simp, fun a ha b hb => by rw [mem_singleton.1 ha, mem_singleton.1 hb]; exact H.irrefl⟩
      · rintro ⟨h1, h2⟩
        by_cases ha : r ∈ u <;> by_cases hb : r' ∈ u
        · exact absurd hadj (h2 r ha r' hb)
        · right; right
          refine eq_singleton_iff_unique_mem.2 ⟨ha, fun x hx => ?_⟩
          rcases mem_insert.1 (h1 hx) with h | h
          · exact h
          · rw [mem_singleton.1 h] at hx; exact absurd hx hb
        · left
          refine eq_singleton_iff_unique_mem.2 ⟨hb, fun x hx => ?_⟩
          rcases mem_insert.1 (h1 hx) with h | h
          · rw [h] at hx; exact absurd hx ha
          · exact mem_singleton.1 h
        · right; left
          refine eq_empty_of_forall_notMem fun x hx => ?_
          rcases mem_insert.1 (h1 hx) with h | h
          · rw [h] at hx; exact ha hx
          · rw [mem_singleton.1 h] at hx; exact hb hx
    · exact List.isChain_cons_cons.2 ⟨(hstep r').symm, List.isChain_cons_cons.2 ⟨hstep r, List.isChain_singleton _⟩⟩

lemma cp_subset {K : Finset V} {r : V} (hr : r ∈ K) : cp H K r ⊆ K := insert_subset hr (filter_subset _ _)

lemma cp_no_edge {K : Finset V} (hK : ∀ r ∈ K, (K.filter fun x => H.Adj r x).card ≤ 1) {r : V} (hr : r ∈ K) :
    ∀ a ∈ cp H K r, ∀ b ∈ K \ cp H K r, ¬ H.Adj a b := by
  intro a ha b hb hadj
  obtain ⟨hbK, hb'⟩ := mem_sdiff.1 hb
  rw [cp, mem_insert, mem_filter] at ha hb'
  push Not at hb'
  rcases ha with rfl | ⟨haK, har⟩
  · exact hb'.2 hbK hadj
  · have := card_le_one.1 (hK a haK) r (mem_filter.2 ⟨hr, har.symm⟩) b (mem_filter.2 ⟨hbK, hadj⟩)
    exact hb'.1 this.symm

/-- Product decomposition. -/
lemma sub_product {F K₀ : Finset V} (hd : Disjoint F K₀) (h : ∀ a ∈ F, ∀ b ∈ K₀, ¬ H.Adj a b) (Y : Finset V) :
    Y ∈ sub H (F ∪ K₀) ↔ ∃ u ∈ sub H F, ∃ z ∈ sub H K₀, Y = symmDiff u z := by
  have hsd : ∀ u z : Finset V, u ⊆ F → z ⊆ K₀ → symmDiff u z = u ∪ z := fun u z hu hz => by
    have : Disjoint u z := disjoint_of_subset_left hu (disjoint_of_subset_right hz hd)
    rw [this.symmDiff_eq_sup, sup_eq_union]
  constructor
  · intro hY
    obtain ⟨h1, h2⟩ := mem_sub.1 hY
    refine ⟨Y ∩ F, mem_sub.2 ⟨inter_subset_right, fun a ha b hb => h2 a (mem_inter.1 ha).1 b (mem_inter.1 hb).1⟩, Y ∩ K₀,
      mem_sub.2 ⟨inter_subset_right, fun a ha b hb => h2 a (mem_inter.1 ha).1 b (mem_inter.1 hb).1⟩, ?_⟩
    rw [hsd _ _ inter_subset_right inter_subset_right, ← inter_union_distrib_left, inter_eq_left.2 h1]
  · rintro ⟨u, hu, z, hz, rfl⟩
    rw [mem_sub] at hu hz
    rw [hsd _ _ hu.1 hz.1, mem_sub]
    refine ⟨union_subset_union hu.1 hz.1, fun a ha b hb hadj => ?_⟩
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact hu.2 a ha b hb hadj
    · exact h a (hu.1 ha) b (hz.1 hb) hadj
    · exact h b (hu.1 hb) a (hz.1 ha) hadj.symm
    · exact hz.2 a ha b hb hadj

lemma symmDiff_inj_right {F K₀ : Finset V} (hd : Disjoint F K₀) {u u' z z' : Finset V} (hu : u ⊆ F) (hu' : u' ⊆ F)
    (hz : z ⊆ K₀) (hz' : z' ⊆ K₀) (h : symmDiff u z = symmDiff u' z') : z = z' := by
  ext x
  have hx : x ∈ symmDiff u z ↔ x ∈ symmDiff u' z' := by rw [h]
  rw [mem_symmDiff, mem_symmDiff] at hx
  by_cases hxK : x ∈ K₀
  · have h1 : x ∉ u := fun hc => disjoint_left.1 hd (hu hc) hxK
    have h2 : x ∉ u' := fun hc => disjoint_left.1 hd (hu' hc) hxK
    tauto
  · exact ⟨fun hc => absurd (hz hc) hxK, fun hc => absurd (hz' hc) hxK⟩

/-- Sweeping over a listing of the rest. -/
lemma sweep_lists {F K₀ : Finset V} (hd : Disjoint F K₀) (h : ∀ a ∈ F, ∀ b ∈ K₀, ¬ H.Adj a b) {M L : List (Finset V)}
    (hM : Lists M (fun u => u ∈ sub H F)) (hL : Lists L (fun z => z ∈ sub H K₀)) :
    Lists (sweep M L) (fun Y => Y ∈ sub H (F ∪ K₀)) where
  nodup := sweep_nodup L M hM.nodup hL.nodup fun u hu u' hu' z hz z' hz' e =>
    symmDiff_inj_right hd (mem_sub.1 ((hM.mem u).1 hu)).1 (mem_sub.1 ((hM.mem u').1 hu')).1
      (mem_sub.1 ((hL.mem z).1 hz)).1 (mem_sub.1 ((hL.mem z').1 hz')).1 e
  mem Y := by
    rw [mem_sweep, sub_product hd h]
    simp only [hM.mem, hL.mem]
  chain := sweep_chain L M (List.ne_nil_of_mem ((hM.mem ∅).2 (empty_mem_sub F))) hM.chain hL.chain

lemma ham_exists (k : ℕ) : ∀ K : Finset V, K.card ≤ k → (∀ r ∈ K, (K.filter fun x => H.Adj r x).card ≤ 1) →
    ∃ L : List (Finset V), Lists L (fun Y => Y ∈ sub H K) := by
  induction k with
  | zero =>
    intro K hK _
    rw [card_eq_zero.1 (Nat.le_zero.1 hK)]
    refine ⟨[∅], by simp, fun Y => ?_, List.isChain_singleton _⟩
    rw [List.mem_singleton, mem_sub, subset_empty]
    exact ⟨fun h => ⟨h, fun a ha => by rw [h] at ha; simp at ha⟩, fun h => h.1⟩
  | succ k ih =>
    intro K hK hp
    rcases K.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
    · exact ih ∅ (by simp) hp
    obtain ⟨M, hM, -⟩ := factor hp hr
    have hcp := cp_subset (H := H) hr
    obtain ⟨L, hL⟩ := ih (K \ cp H K r) (by
      have h1 : (K \ cp H K r).card < K.card := card_lt_card ⟨sdiff_subset, fun h => by
        have := h hr; rw [mem_sdiff] at this; exact this.2 (mem_insert_self _ _)⟩
      omega) fun a ha => (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hp a (mem_sdiff.1 ha).1)
    have := sweep_lists disjoint_sdiff (cp_no_edge hp hr) hM hL
    rw [union_sdiff_of_subset hcp] at this
    exact ⟨_, this⟩

/-- **A Hamiltonian path through a given edge.** -/
lemma ham_edge {K : Finset V} (hp : ∀ r ∈ K, (K.filter fun x => H.Adj r x).card ≤ 1) {y : Finset V} {r : V} (hr : r ∈ K)
    (hy : y ∈ sub H K) (hy' : tog r y ∈ sub H K) :
    ∃ A B, Lists (A ++ y :: tog r y :: B) (fun Y => Y ∈ sub H K) := by
  obtain ⟨M, hM, hpair⟩ := factor hp hr
  have hcp := cp_subset (H := H) hr
  obtain ⟨L, hL⟩ := ham_exists _ (K \ cp H K r) le_rfl fun a ha =>
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hp a (mem_sdiff.1 ha).1)
  have hS := sweep_lists disjoint_sdiff (cp_no_edge hp hr) hM hL
  rw [union_sdiff_of_subset hcp] at hS
  set z := y \ cp H K r with hz
  have hzL : z ∈ L := (hL.mem z).2 (mem_sub.2 ⟨sdiff_subset_sdiff (mem_sub.1 hy).1 subset_rfl,
    fun a ha b hb => (mem_sub.1 hy).2 a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1⟩)
  -- neighbours of `r` are not in `y`
  have hnot : ∀ x ∈ cp H K r, x ≠ r → x ∉ y := by
    intro x hx hxr hxy
    have hadj : H.Adj r x := (mem_filter.1 ((mem_insert.1 hx).resolve_left hxr)).2
    by_cases hry : r ∈ y
    · exact (mem_sub.1 hy).2 r hry x hxy hadj
    · exact (mem_sub.1 hy').2 r (mem_tog.2 (Or.inl ⟨rfl, hry⟩)) x ((mem_tog_of_ne hxr).2 hxy) hadj
  have hrz : r ∉ z := fun h => (mem_sdiff.1 h).2 (mem_insert_self _ _)
  have e0 : symmDiff ∅ z = z := bot_symmDiff z
  have e1 : symmDiff {r} z = tog r z := symmDiff_comm _ _
  have hyz : y = z ∨ y = tog r z := by
    by_cases hry : r ∈ y
    · right
      rw [tog_of_notMem hrz]
      ext x
      rw [mem_insert, hz, mem_sdiff]
      constructor
      · intro hx
        by_cases hxr : x = r
        · exact Or.inl hxr
        · exact Or.inr ⟨hx, fun hc => hnot x hc hxr hx⟩
      · rintro (rfl | h)
        · exact hry
        · exact h.1
    · left
      ext x
      rw [hz, mem_sdiff]
      refine ⟨fun hx => ⟨hx, fun hc => ?_⟩, fun h => h.1⟩
      by_cases hxr : x = r
      · rw [hxr] at hx; exact hry hx
      · exact hnot x hc hxr hx
  have hrev : ∀ (A B : List (Finset V)) (a b : Finset V), (A ++ a :: b :: B).reverse = B.reverse ++ b :: a :: A.reverse :=
    fun A B a b => by simp
  rcases sweep_pair L M hzL ∅ {r} hpair with ⟨A, B, e⟩ | ⟨A, B, e⟩ <;> rw [e0, e1] at e
  · rcases hyz with h | h
    · exact ⟨A, B, by rw [h, ← e]; exact hS⟩
    · refine ⟨B.reverse, A.reverse, ?_⟩
      rw [h, tog_tog, ← hrev, ← e]; exact hS.reverse
  · rcases hyz with h | h
    · refine ⟨B.reverse, A.reverse, ?_⟩
      rw [h, ← hrev, ← e]; exact hS.reverse
    · exact ⟨A, B, by rw [h, tog_tog, ← e]; exact hS⟩

/-- **A Hamiltonian path of the product with an edge** (change of `d`), between `y ∆ C` and `tog r y ∆ C`, where `C` is `∅` or
`{d}`; the corresponding edge of the other copy is used. -/
lemma ham_double {K : Finset V} (hp : ∀ r ∈ K, (K.filter fun x => H.Adj r x).card ≤ 1) {y : Finset V} {r d : V}
    (hr : r ∈ K) (hy : y ∈ sub H K) (hy' : tog r y ∈ sub H K) (hd : d ∉ K) {C : Finset V} (hC : C = ∅ ∨ C = {d}) :
    ∃ t₁ t₂ : List (Finset V), Lists (symmDiff y C :: t₁ ++ symmDiff y (tog d C) :: symmDiff (tog r y) (tog d C) :: t₂)
      (fun Y => ∃ Z ∈ sub H K, Y = Z ∨ Y = symmDiff Z {d}) ∧
      (symmDiff y (tog d C) :: symmDiff (tog r y) (tog d C) :: t₂).getLast? = some (symmDiff (tog r y) C) := by
  obtain ⟨A, B, hL⟩ := ham_edge hp hr hy hy'
  set y' := tog r y with hy'd
  set C' := tog d C with hC'
  set L := A ++ y :: y' :: B with hLd
  have hCC : (C = ∅ ∧ C' = {d}) ∨ (C = {d} ∧ C' = ∅) := by
    rcases hC with h | h
    · left; refine ⟨h, ?_⟩; rw [hC', h, tog_of_notMem (notMem_empty d)]; simp
    · right; refine ⟨h, ?_⟩; rw [hC', h, tog_of_mem (mem_singleton_self d)]; simp
  have hdC : ∀ Z ∈ sub H K, ∀ Z' ∈ sub H K, symmDiff Z C ≠ symmDiff Z' C' := by
    intro Z hZ Z' hZ' h
    have h1 : d ∉ Z := fun hc => hd ((mem_sub.1 hZ).1 hc)
    have h2 : d ∉ Z' := fun hc => hd ((mem_sub.1 hZ').1 hc)
    have h3 : d ∈ symmDiff Z C ↔ d ∈ symmDiff Z' C' := by rw [h]
    rw [mem_symmDiff, mem_symmDiff] at h3
    rcases hCC with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at h3 <;> simp [h1, h2] at h3
  have hstepC : ∀ Z, Step (symmDiff Z C) (symmDiff Z C') := fun Z => ⟨d, by
    rw [hC', symmDiff_comm Z C, tog_symmDiff, symmDiff_comm]⟩
  -- the three pieces
  set P₁ := (y :: A.reverse).map fun Y => symmDiff Y C with hP₁
  set P₂ := L.map fun Y => symmDiff Y C' with hP₂
  set P₃ := (B.reverse ++ [y']).map fun Y => symmDiff Y C with hP₃
  have hLA : L = (A ++ [y]) ++ (y' :: B) := by rw [hLd]; simp
  have hch := hL.chain
  rw [hLA] at hch
  obtain ⟨hchA, hchB, -⟩ := List.isChain_append.1 hch
  have hnd := hL.nodup
  rw [hLA] at hnd
  obtain ⟨hndA, hndB, hndAB⟩ := List.nodup_append.1 hnd
  have hrA : y :: A.reverse = (A ++ [y]).reverse := by simp
  have hrB : B.reverse ++ [y'] = (y' :: B).reverse := by simp
  have hinA : ∀ Z ∈ A ++ [y], Z ∈ sub H K := fun Z hZ => (hL.mem Z).1 (by rw [hLA]; exact List.mem_append_left _ hZ)
  have hinB : ∀ Z ∈ y' :: B, Z ∈ sub H K := fun Z hZ => (hL.mem Z).1 (by rw [hLA]; exact List.mem_append_right _ hZ)
  have hlist : symmDiff y C :: (A.reverse.map (fun Y => symmDiff Y C) ++ A.map fun Y => symmDiff Y C') ++
      symmDiff y C' :: symmDiff y' C' :: (B.map (fun Y => symmDiff Y C') ++ P₃) = P₁ ++ (P₂ ++ P₃) := by
    rw [hP₁, hP₂, hLd]; simp
  refine ⟨A.reverse.map (fun Y => symmDiff Y C) ++ A.map fun Y => symmDiff Y C', B.map (fun Y => symmDiff Y C') ++ P₃,
    ⟨?_, fun Y => ?_, ?_⟩, ?_⟩
  · rw [hlist]
    refine List.nodup_append.2 ⟨?_, List.nodup_append.2 ⟨hL.nodup.map (shift_injective C'), ?_, ?_⟩, ?_⟩
    · rw [hP₁, hrA]; exact (List.nodup_reverse.2 hndA).map (shift_injective C)
    · rw [hP₃, hrB]; exact (List.nodup_reverse.2 hndB).map (shift_injective C)
    · rintro a ha b hb rfl
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 ha
      obtain ⟨Z', hZ', e⟩ := List.mem_map.1 hb
      rw [hrB, List.mem_reverse] at hZ'
      exact hdC Z' (hinB Z' hZ') Z ((hL.mem Z).1 hZ) e
    · rintro a ha b hb rfl
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 ha
      rw [hrA, List.mem_reverse] at hZ
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨Z', hZ', e⟩ := List.mem_map.1 hb
        exact hdC Z (hinA Z hZ) Z' ((hL.mem Z').1 hZ') e.symm
      · obtain ⟨Z', hZ', e⟩ := List.mem_map.1 hb
        rw [hrB, List.mem_reverse] at hZ'
        exact hndAB Z hZ Z' hZ' (shift_injective C e).symm
  · rw [hlist, List.mem_append, List.mem_append, hP₁, hP₂, hP₃, hrA, hrB, List.mem_map, List.mem_map, List.mem_map]
    have hor : ∀ Z, Y = symmDiff Z C ∨ Y = symmDiff Z C' ↔ Y = Z ∨ Y = symmDiff Z {d} := by
      intro Z
      have e : symmDiff Z ∅ = Z := symmDiff_bot Z
      rcases hCC with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2, e]
      exact or_comm
    constructor
    · rintro (⟨Z, hZ, rfl⟩ | ⟨Z, hZ, rfl⟩ | ⟨Z, hZ, rfl⟩)
      · exact ⟨Z, hinA Z (List.mem_reverse.1 hZ), (hor Z).1 (Or.inl rfl)⟩
      · exact ⟨Z, (hL.mem Z).1 hZ, (hor Z).1 (Or.inr rfl)⟩
      · exact ⟨Z, hinB Z (List.mem_reverse.1 hZ), (hor Z).1 (Or.inl rfl)⟩
    · rintro ⟨Z, hZ, h⟩
      rcases (hor Z).2 h with h | h
      · have := (hL.mem Z).2 hZ
        rw [hLA] at this
        rcases List.mem_append.1 this with h' | h'
        · exact Or.inl ⟨Z, List.mem_reverse.2 h', h.symm⟩
        · exact Or.inr (Or.inr ⟨Z, List.mem_reverse.2 h', h.symm⟩)
      · exact Or.inr (Or.inl ⟨Z, (hL.mem Z).2 hZ, h.symm⟩)
  · rw [hlist]
    have hsym : ∀ {l : List (Finset V)}, l.IsChain Step → l.reverse.IsChain Step := fun h =>
      List.isChain_reverse.2 (h.imp fun _ _ h => h.symm)
    refine List.isChain_append.2 ⟨?_, List.isChain_append.2 ⟨chain_shift hL.chain C', ?_, fun x hx w hw => ?_⟩,
      fun x hx w hw => ?_⟩
    · rw [hP₁, hrA]; exact chain_shift (hsym hchA) C
    · rw [hP₃, hrB]; exact chain_shift (hsym hchB) C
    · rw [hP₂, List.getLast?_map, hLA, List.getLast?_append] at hx
      rw [hP₃, hrB, List.head?_map, List.head?_reverse] at hw
      obtain ⟨Z, hZ⟩ : ∃ Z, (y' :: B).getLast? = some Z := ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
      rw [hZ] at hx hw
      simp only [Option.some_or, Option.map_some, Option.mem_def, Option.some.injEq] at hx hw
      rw [← hx, ← hw]; exact (hstepC Z).symm
    · rw [hP₁, hrA, List.getLast?_map, List.getLast?_reverse] at hx
      obtain ⟨Z, hZ⟩ : ∃ Z, (A ++ [y]).head? = some Z := ⟨_, List.head?_eq_some_head (by simp)⟩
      have hw' : (P₂ ++ P₃).head? = some (symmDiff Z C') := by
        rw [List.head?_append, hP₂, List.head?_map, hLA, List.head?_append, hZ]; rfl
      rw [hw'] at hw
      rw [hZ] at hx
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx hw
      rw [← hx, ← hw]; exact hstepC Z
  · rw [hP₃]
    have : symmDiff y C' :: symmDiff y' C' :: (B.map (fun Y => symmDiff Y C') ++
        (B.reverse ++ [y']).map fun Y => symmDiff Y C) =
        (symmDiff y C' :: symmDiff y' C' :: (B.map (fun Y => symmDiff Y C') ++ B.reverse.map fun Y => symmDiff Y C)) ++
          [symmDiff y' C] := by simp
    rw [this, List.getLast?_append]; rfl

end IndepPos
