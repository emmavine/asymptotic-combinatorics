module

public import TwoFactorizations.TaylorCount

/-!
# The number of 2-factors which contain a given graph: the induction

A vertex of degree 2 is contracted; when there is none, the graph is a matching and an isolated edge is contracted.
-/

@[expose] public section

namespace TwoFactorizations.Taylor

open Finset
open TwoFactorizations.TFC
open OneFactorizations.Inclusion (symmDiff_adj' card_symmDiff_nbrs card_symmDiff_same)
open scoped Classical

noncomputable section

variable {N : ℕ}

lemma nb_congr {H K : SimpleGraph (Fin N)} {z : Fin N} (h : ∀ y, H.Adj z y ↔ K.Adj z y) : nb H z = nb K z :=
  congrArg card (filter_congr fun y _ => h y)

lemma nb_pair {H : SimpleGraph (Fin N)} {z p q : Fin N} (hpq : p ≠ q) (h : ∀ y, H.Adj z y ↔ y = p ∨ y = q) :
    nb H z = 2 := by
  have : univ.filter (H.Adj z) = {p, q} := by ext y; simp [h]
  unfold nb; rw [this, card_pair hpq]

lemma nb_del {H K : SimpleGraph (Fin N)} {z x : Fin N} (hx : H.Adj z x) (h : ∀ y, K.Adj z y ↔ y ≠ x ∧ H.Adj z y) :
    nb K z + 1 = nb H z := by
  have : univ.filter (K.Adj z) = (univ.filter (H.Adj z)).erase x := by
    ext y; simp [h]
  unfold nb; rw [this, card_erase_add_one (by simpa using hx)]

lemma nb_mono {H K : SimpleGraph (Fin N)} (h : K ≤ H) (z : Fin N) : nb K z ≤ nb H z :=
  card_le_card fun y hy => by simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact h hy

lemma triple_card {x u w : Fin N} (h1 : x ≠ u) (h2 : x ≠ w) (h3 : u ≠ w) : ({x, u, w} : Finset (Fin N)).card = 3 := by
  rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3]

lemma card_erase2 {S : Finset (Fin N)} {x u w : Fin N} (hx : x ∈ S) (hu : u ∈ S) (hw : w ∈ S) (h1 : x ≠ u)
    (h2 : x ≠ w) (h3 : u ≠ w) : ((S.erase x) \ {u, w}).card + 3 = S.card := by
  have : (S.erase x) \ {u, w} = S \ {x, u, w} := by
    ext z; simp only [mem_sdiff, mem_erase, mem_insert, mem_singleton]; tauto
  have hs : ({x, u, w} : Finset (Fin N)) ⊆ S := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hc := card_le_card hs
  rw [this, card_sdiff_of_subset hs, triple_card h1 h2 h3]
  rw [triple_card h1 h2 h3] at hc
  omega

/-- Triangles. -/
lemma case_triangle {S : Finset (Fin N)} {H : SimpleGraph (Fin N)} (hd : ∀ z, nb H z ≤ 2)
    (hS : ∀ z ∉ S, nb H z = 0) {x u w : Fin N} (hxu : H.Adj x u) (hxw : H.Adj x w) (huw : H.Adj u w)
    (ih : ∀ (S' : Finset (Fin N)) (K : SimpleGraph (Fin N)), S'.card < S.card → (∀ z, nb K z ≤ 2) →
      (∀ z ∉ S', nb K z = 0) → Good S' K) : Good S H := by
  have h1 := hxu.ne
  have h2 := hxw.ne
  have h3 := huw.ne
  obtain ⟨t1, t2, t3, t4⟩ := tri_adj h1 h2 h3
  have a1 := nb_two' (hd x) h3 hxu hxw
  have a2 := nb_two' (hd u) h2 hxu.symm huw
  have a3 := nb_two' (hd w) h1 hxw.symm huw.symm
  have memS : ∀ z y, H.Adj z y → z ∈ S := fun z y h => by
    by_contra hz; exact (nb_pos h).ne' (hS z hz)
  have hxS := memS _ _ hxu
  have huS := memS _ _ huw
  have hwS := memS _ _ huw.symm
  set T := tri x u w with hT
  set K : SimpleGraph (Fin N) := H \ T with hK
  have Kadj : ∀ a b, K.Adj a b ↔ H.Adj a b ∧ ¬T.Adj a b := fun a b => SimpleGraph.sdiff_adj H T a b
  have k1 : ∀ y, ¬K.Adj x y := fun y => by rw [Kadj, a1, t1]; tauto
  have k2 : ∀ y, ¬K.Adj u y := fun y => by rw [Kadj, a2, t2]; tauto
  have k3 : ∀ y, ¬K.Adj w y := fun y => by rw [Kadj, a3, t3]; tauto
  have k4 : ∀ z, z ≠ x → z ≠ u → z ≠ w → ∀ y, H.Adj z y ↔ K.Adj z y := fun z b1 b2 b3 y => by
    rw [Kadj]; exact ⟨fun h => ⟨h, t4 z b1 b2 b3 y⟩, fun h => h.1⟩
  have n4 : ∀ z, z ≠ x → z ≠ u → z ≠ w → nb H z = nb K z := fun z b1 b2 b3 =>
    nb_congr (k4 z b1 b2 b3)
  have n1 : nb H x = 2 ∧ nb H u = 2 ∧ nb H w = 2 := ⟨nb_pair h3 a1, nb_pair h2 a2, nb_pair h1 a3⟩
  have m1 : nb K x = 0 ∧ nb K u = 0 ∧ nb K w = 0 := ⟨nb_eq_zero.2 k1, nb_eq_zero.2 k2, nb_eq_zero.2 k3⟩
  have cl : ∀ z, z ≠ x → z ≠ u → z ≠ w →
      (z ∈ D1 H ↔ z ∈ D1 K) ∧ (z ∈ D1' H ↔ z ∈ D1' K) ∧ (z ∈ D2 H ↔ z ∈ D2 K) := by
    intro z b1 b2 b3
    refine cls_congr (k4 z b1 b2 b3) fun y hy => n4 y ?_ ?_ ?_
    · rintro rfl; rcases (a1 z).1 hy.symm with h | h <;> contradiction
    · rintro rfl; rcases (a2 z).1 hy.symm with h | h <;> contradiction
    · rintro rfl; rcases (a3 z).1 hy.symm with h | h <;> contradiction
  have e1 : D1 H = D1 K := by
    ext z
    by_cases b1 : z = x
    · subst b1; simp [mem_D1, n1.1, m1.1]
    by_cases b2 : z = u
    · subst b2; simp [mem_D1, n1.2.1, m1.2.1]
    by_cases b3 : z = w
    · subst b3; simp [mem_D1, n1.2.2, m1.2.2]
    exact (cl z b1 b2 b3).1
  have e2 : D1' H = D1' K := by
    ext z
    by_cases b1 : z = x
    · subst b1; simp [mem_D1', n1.1, m1.1]
    by_cases b2 : z = u
    · subst b2; simp [mem_D1', n1.2.1, m1.2.1]
    by_cases b3 : z = w
    · subst b3; simp [mem_D1', n1.2.2, m1.2.2]
    exact (cl z b1 b2 b3).2.1
  have e3 : (D2 H).card = (D2 K).card + 3 := by
    have : D2 H = D2 K ∪ {x, u, w} := by
      ext z
      rw [mem_union, mem_insert, mem_insert, mem_singleton]
      by_cases b1 : z = x
      · subst b1; simp [mem_D2, n1.1]
      by_cases b2 : z = u
      · subst b2; simp [mem_D2, n1.2.1]
      by_cases b3 : z = w
      · subst b3; simp [mem_D2, n1.2.2]
      rw [(cl z b1 b2 b3).2.2]; simp [b1, b2, b3]
    rw [this, card_union_of_disjoint, triple_card h1 h2 h3]
    refine disjoint_left.2 fun z hz hz' => ?_
    rw [mem_D2] at hz
    rw [mem_insert, mem_insert, mem_singleton] at hz'
    rcases hz' with rfl | rfl | rfl
    · rw [m1.1] at hz; omega
    · rw [m1.2.1] at hz; omega
    · rw [m1.2.2] at hz; omega
  set S0 := S.erase x with hS0
  have hx0 : x ∉ S0 := notMem_erase x S
  have hu0 : u ∈ S0 := mem_erase.2 ⟨h1.symm, huS⟩
  have hw0 : w ∈ S0 := mem_erase.2 ⟨h2.symm, hwS⟩
  have hins : insert x S0 = S := insert_erase hxS
  have hc := card_erase2 hxS huS hwS h1 h2 h3
  rw [← hS0] at hc
  have hcnt : cnt S H = cnt (S0 \ {u, w}) K := by
    rw [← card_triangle hx0 hu0 hw0 h3 (K := K) fun a b h => ((Kadj a b).1 h).2, hins]
    unfold cnt
    refine congrArg card (filter_congr fun F _ => ?_)
    constructor
    · intro h
      exact ⟨fun a b hab => h ((Kadj a b).1 hab).1, ⟨h hxu, h hxw⟩, h huw⟩
    · rintro ⟨h, ⟨b1, b2⟩, b3⟩ a b hab
      by_cases ht : T.Adj a b
      · rw [hT, tri, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht.1 with h' | h' | h' <;> rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [b1, b1.symm, b2, b2.symm, b3, b3.symm]
      · exact h ((Kadj a b).2 ⟨hab, ht⟩)
  have hKd : ∀ z, nb K z ≤ 2 := fun z => (nb_mono sdiff_le z).trans (hd z)
  have hKS : ∀ z ∉ S0 \ {u, w}, nb K z = 0 := by
    intro z hz
    by_cases b1 : z = x
    · subst b1; exact m1.1
    by_cases b2 : z = u
    · subst b2; exact m1.2.1
    by_cases b3 : z = w
    · subst b3; exact m1.2.2
    rw [← n4 z b1 b2 b3]
    refine hS z fun h => hz ?_
    simp [hS0, b1, b2, b3, h]
  obtain ⟨g1, g2, g3, g4⟩ := ih _ K (by omega) hKd hKS
  refine ⟨by rw [e1]; exact g1, by rw [e2]; exact g2, classes_le hS, ?_⟩
  rw [hcnt, g4, e1, e2, e3]
  congr 1
  omega

/-- A vertex of degree 2 whose neighbours are not adjacent. -/
lemma case_path {S : Finset (Fin N)} {H : SimpleGraph (Fin N)} (hd : ∀ z, nb H z ≤ 2)
    (hS : ∀ z ∉ S, nb H z = 0) {x u w : Fin N} (h3 : u ≠ w) (hxu : H.Adj x u) (hxw : H.Adj x w) (huw : ¬H.Adj u w)
    (ih : ∀ (S' : Finset (Fin N)) (K : SimpleGraph (Fin N)), S'.card < S.card → (∀ z, nb K z ≤ 2) →
      (∀ z ∉ S', nb K z = 0) → Good S' K) : Good S H := by
  have h1 := hxu.ne
  have h2 := hxw.ne
  obtain ⟨t1, t2, t3, t4⟩ := tri_adj h1 h2 h3
  have a1 := nb_two' (hd x) h3 hxu hxw
  have memS : ∀ z y, H.Adj z y → z ∈ S := fun z y h => by
    by_contra hz; exact (nb_pos h).ne' (hS z hz)
  have hxS := memS _ _ hxu
  have huS := memS _ _ hxu.symm
  have hwS := memS _ _ hxw.symm
  set T := tri x u w with hT
  set K : SimpleGraph (Fin N) := H \ T with hK
  set H1 : SimpleGraph (Fin N) := symmDiff H T with hH1
  have Kadj : ∀ a b, K.Adj a b ↔ H.Adj a b ∧ ¬T.Adj a b := fun a b => SimpleGraph.sdiff_adj H T a b
  have Hadj : ∀ a b, H1.Adj a b ↔ (H.Adj a b ∧ ¬T.Adj a b) ∨ (T.Adj a b ∧ ¬H.Adj a b) := fun a b => symmDiff_adj' H T a b
  have nHx : nb H x = 2 := nb_pair h3 a1
  have nx1 : nb H1 x = 0 := nb_eq_zero.2 fun y => by rw [Hadj, a1, t1]; tauto
  have nu1 : nb H1 u = nb H u := card_symmDiff_swap H T u x w t2 (Or.inl ⟨hxu.symm, huw⟩)
  have nw1 : nb H1 w = nb H w := card_symmDiff_swap H T w x u t3 (Or.inl ⟨hxw.symm, fun h => huw h.symm⟩)
  have nz1 : ∀ z, z ≠ x → z ≠ u → z ≠ w → nb H1 z = nb H z := fun z b1 b2 b3 => card_symmDiff_same H T z (t4 z b1 b2 b3)
  have nz : ∀ z, z ≠ x → nb H z = nb H1 z := by
    intro z b1
    by_cases b2 : z = u
    · subst b2; exact nu1.symm
    by_cases b3 : z = w
    · subst b3; exact nw1.symm
    exact (nz1 z b1 b2 b3).symm
  have auw : H1.Adj u w := (Hadj u w).2 (Or.inr ⟨(t2 w).2 (Or.inr rfl), huw⟩)
  have kx : ∀ y, ¬K.Adj x y := fun y => by rw [Kadj, a1, t1]; tauto
  have nKx : nb K x = 0 := nb_eq_zero.2 kx
  have nKu : nb K u + 1 = nb H u := nb_del hxu.symm fun y => by
    rw [Kadj, t2]
    exact ⟨fun ⟨h, h'⟩ => ⟨fun e => h' (Or.inl e), h⟩, fun ⟨h, h'⟩ => ⟨h', fun e => e.elim h fun e => huw (e ▸ h')⟩⟩
  have nKw : nb K w + 1 = nb H w := nb_del hxw.symm fun y => by
    rw [Kadj, t3]
    exact ⟨fun ⟨h, h'⟩ => ⟨fun e => h' (Or.inl e), h⟩,
      fun ⟨h, h'⟩ => ⟨h', fun e => e.elim h fun e => huw (e ▸ h').symm⟩⟩
  have nKz : ∀ z, z ≠ x → z ≠ u → z ≠ w → nb H z = nb K z := fun z b1 b2 b3 =>
    nb_congr fun y => by rw [Kadj]; exact ⟨fun h => ⟨h, t4 z b1 b2 b3 y⟩, fun h => h.1⟩
  have hz1 : ∀ z, z ≠ x → z ≠ u → z ≠ w → ∀ y, H.Adj z y → y ≠ x := by
    rintro z b1 b2 b3 y hy rfl
    rcases (a1 z).1 hy.symm with h | h <;> contradiction
  -- the classes of `H1`
  have cl1 : ∀ z, z ≠ x → z ≠ u → z ≠ w →
      (z ∈ D1 H ↔ z ∈ D1 H1) ∧ (z ∈ D1' H ↔ z ∈ D1' H1) ∧ (z ∈ D2 H ↔ z ∈ D2 H1) := by
    intro z b1 b2 b3
    refine cls_congr (fun y => ?_) fun y hy => nz y (hz1 z b1 b2 b3 y hy)
    have := t4 z b1 b2 b3 y
    rw [Hadj]; tauto
  set S0 := S.erase x with hS0
  have hx0 : x ∉ S0 := notMem_erase x S
  have hu0 : u ∈ S0 := mem_erase.2 ⟨h1.symm, huS⟩
  have hw0 : w ∈ S0 := mem_erase.2 ⟨h2.symm, hwS⟩
  have hins : insert x S0 = S := insert_erase hxS
  have hc := card_erase2 hxS huS hwS h1 h2 h3
  rw [← hS0] at hc
  have hc0 : S0.card + 1 = S.card := card_erase_add_one hxS
  have hsplit : cnt S H = cnt S0 H1 + cnt (S0 \ {u, w}) K := by
    have hKT : ∀ a b, K.Adj a b → ¬T.Adj a b := fun a b h => ((Kadj a b).1 h).2
    have e1 : cnt S0 H1 = ((Tg S0).filter fun F => K ≤ F ∧ F.Adj u w).card := by
      unfold cnt
      refine congrArg card (filter_congr fun F _ => ?_)
      constructor
      · intro h
        exact ⟨fun a b hab => h ((Hadj a b).2 (Or.inl ((Kadj a b).1 hab))), h auw⟩
      · rintro ⟨h, h'⟩ a b hab
        rcases (Hadj a b).1 hab with h'' | ⟨ht, hn⟩
        · exact h ((Kadj a b).2 h'')
        · rw [hT, tri, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht.1 with h' | h' | h' <;> rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hxu hn
          · exact absurd hxu.symm hn
          · exact absurd hxw hn
          · exact absurd hxw.symm hn
          · assumption
          · exact SimpleGraph.Adj.symm ‹_›
    have e0 : cnt S H = ((Tg S).filter fun F => K ≤ F ∧ (F.Adj x u ∧ F.Adj x w)).card := by
      unfold cnt
      refine congrArg card (filter_congr fun F _ => ?_)
      constructor
      · intro h
        exact ⟨fun a b hab => h ((Kadj a b).1 hab).1, h hxu, h hxw⟩
      · rintro ⟨h, b1, b2⟩ a b hab
        by_cases ht : T.Adj a b
        · rw [hT, tri, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht.1 with h' | h' | h' <;> rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact b1
          · exact b1.symm
          · exact b2
          · exact b2.symm
          · exact absurd hab huw
          · exact absurd hab.symm huw
        · exact h ((Kadj a b).2 ⟨hab, ht⟩)
    rw [e0, e1, ← card_contract hx0 hu0 hw0 h3 hKT, ← card_triangle hx0 hu0 hw0 h3 hKT, hins,
      ← card_filter_add_card_filter_not (s := (Tg S).filter fun F => K ≤ F ∧ (F.Adj x u ∧ F.Adj x w))
        (fun F => F.Adj u w), filter_filter, filter_filter, add_comm]
    simp only [and_assoc]
  have hd1 : ∀ z, nb H1 z ≤ 2 := by
    intro z
    by_cases b1 : z = x
    · subst b1; omega
    · rw [← nz z b1]; exact hd z
  have hS1 : ∀ z ∉ S0, nb H1 z = 0 := by
    intro z hz
    by_cases b1 : z = x
    · subst b1; exact nx1
    · rw [← nz z b1]; exact hS z fun h => hz (mem_erase.2 ⟨b1, h⟩)
  have g := ih S0 H1 (by omega) hd1 hS1
  have e3 : (D2 H).card = (D2 H1).card + 1 := by
    have : D2 H1 = (D2 H).erase x := by
      ext z
      rw [mem_erase, mem_D2, mem_D2]
      by_cases b1 : z = x
      · subst b1; simp [nx1]
      · rw [nz z b1]; simp [b1]
    rw [this, card_erase_add_one (mem_D2.2 nHx)]
  by_cases hbig : nb H u = 1 ∧ nb H w = 1
  · -- the component is the path `u x w`
    obtain ⟨hu1, hw1⟩ := hbig
    have clu : ∀ z, z = u ∨ z = w → z ∉ D1 H ∧ z ∈ D1' H ∧ z ∈ D1 H1 ∧ z ∉ D1' H1 := by
      have key : ∀ z z' : Fin N, H.Adj x z → nb H z = 1 → H1.Adj z z' → nb H1 z = 1 → nb H1 z' = 1 →
          z ∉ D1 H ∧ z ∈ D1' H ∧ z ∈ D1 H1 ∧ z ∉ D1' H1 := by
        intro z z' c1 c2 c3 c4 c5
        refine ⟨fun h => ?_, mem_D1'.2 ⟨c2, x, c1.symm, nHx⟩, mem_D1.2 ⟨c4, z', c3, c5⟩, fun h => ?_⟩
        · obtain ⟨_, y, hy, hy'⟩ := mem_D1.1 h
          rw [nb_one c2 c1.symm hy, nHx] at hy'; omega
        · obtain ⟨_, y, hy, hy'⟩ := mem_D1'.1 h
          rw [nb_one c4 c3 hy, c5] at hy'; omega
      rintro z (rfl | rfl)
      · exact key _ _ hxu hu1 auw (nu1.trans hu1) (nw1.trans hw1)
      · exact key _ _ hxw hw1 auw.symm (nw1.trans hw1) (nu1.trans hu1)
    have x0 : x ∉ D1 H ∧ x ∉ D1' H ∧ x ∉ D1 H1 ∧ x ∉ D1' H1 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mem_D1, nHx]; omega
      · rw [mem_D1', nHx]; omega
      · rw [mem_D1, nx1]; omega
      · rw [mem_D1', nx1]; omega
    have pu : (D1 H1).card = (D1 H).card + 2 := by
      have : D1 H1 = D1 H ∪ {u, w} := by
        ext z
        rw [mem_union, mem_insert, mem_singleton]
        by_cases b1 : z = x
        · subst b1; simp [x0.1, x0.2.2.1, h1, h2]
        by_cases b2 : z = u ∨ z = w
        · simp [(clu z b2).2.2.1, b2]
        · rw [not_or] at b2; rw [(cl1 z b1 b2.1 b2.2).1]; simp [b2.1, b2.2]
      rw [this, card_union_of_disjoint, card_pair h3]
      refine disjoint_left.2 fun z hz hz' => (clu z (by simpa using hz')).1 hz
    have pw : (D1' H).card = (D1' H1).card + 2 := by
      have : D1' H = D1' H1 ∪ {u, w} := by
        ext z
        rw [mem_union, mem_insert, mem_singleton]
        by_cases b1 : z = x
        · subst b1; simp [x0.2.1, x0.2.2.2, h1, h2]
        by_cases b2 : z = u ∨ z = w
        · simp [(clu z b2).2.1, b2]
        · rw [not_or] at b2; rw [(cl1 z b1 b2.1 b2.2).2.1]; simp [b2.1, b2.2]
      rw [this, card_union_of_disjoint, card_pair h3]
      refine disjoint_left.2 fun z hz hz' => (clu z (by simpa using hz')).2.2.2 hz
    have hKu : nb K u = 0 := by omega
    have hKw : nb K w = 0 := by omega
    have hKd : ∀ z, nb K z ≤ 2 := fun z => (nb_mono sdiff_le z).trans (hd z)
    have hKS : ∀ z ∉ S0 \ {u, w}, nb K z = 0 := by
      intro z hz
      by_cases b1 : z = x
      · subst b1; exact nKx
      by_cases b2 : z = u
      · subst b2; exact hKu
      by_cases b3 : z = w
      · subst b3; exact hKw
      rw [← nKz z b1 b2 b3]
      refine hS z fun h => hz ?_
      simp [hS0, b1, b2, b3, h]
    have clK : ∀ z, z ≠ x → z ≠ u → z ≠ w →
        (z ∈ D1 H ↔ z ∈ D1 K) ∧ (z ∈ D1' H ↔ z ∈ D1' K) ∧ (z ∈ D2 H ↔ z ∈ D2 K) := by
      intro z b1 b2 b3
      refine cls_congr (fun y => ?_) fun y hy => nKz y (hz1 z b1 b2 b3 y hy) ?_ ?_
      · rw [Kadj]; exact ⟨fun h => ⟨h, t4 z b1 b2 b3 y⟩, fun h => h.1⟩
      · rintro rfl; exact b1 (nb_one hu1 hxu.symm hy.symm)
      · rintro rfl; exact b1 (nb_one hw1 hxw.symm hy.symm)
    have q1 : (D1 K).card = (D1 H).card := by
      refine congrArg card (ext fun z => ?_)
      by_cases b1 : z = x
      · subst b1; simp [mem_D1, nKx, nHx]
      by_cases b2 : z = u
      · subst b2; simp [(clu z (Or.inl rfl)).1, mem_D1, hKu]
      by_cases b3 : z = w
      · subst b3; simp [(clu z (Or.inr rfl)).1, mem_D1, hKw]
      exact (clK z b1 b2 b3).1.symm
    have q2 : (D1' K).card = (D1' H1).card := by
      refine congrArg card (ext fun z => ?_)
      by_cases b1 : z = x
      · subst b1; simp [mem_D1', nKx, nx1]
      by_cases b2 : z = u
      · subst b2; simp [(clu z (Or.inl rfl)).2.2.2, mem_D1', hKu]
      by_cases b3 : z = w
      · subst b3; simp [(clu z (Or.inr rfl)).2.2.2, mem_D1', hKw]
      rw [← (clK z b1 b2 b3).2.1, ← (cl1 z b1 b2 b3).2.1]
    have q3 : (D2 K).card = (D2 H1).card := by
      refine congrArg card (ext fun z => ?_)
      by_cases b1 : z = x
      · subst b1; simp [mem_D2, nKx, nx1]
      by_cases b2 : z = u
      · subst b2; simp [mem_D2, hKu, nu1, hu1]
      by_cases b3 : z = w
      · subst b3; simp [mem_D2, hKw, nw1, hw1]
      rw [← (clK z b1 b2 b3).2.2, ← (cl1 z b1 b2 b3).2.2]
    have gK := ih (S0 \ {u, w}) K (by omega) hKd hKS
    obtain ⟨g1, g2, g3, g4⟩ := g
    obtain ⟨r1, r2, r3, r4⟩ := gK
    rw [q1] at r1 r3 r4
    rw [q2] at r2 r3 r4
    rw [q3] at r3 r4
    refine ⟨r1, by rw [pw]; exact g2.add (by decide), classes_le hS, ?_⟩
    rw [hsplit, Nat.cast_add, g4, r4, pu, pw, e3, show ((D1 H).card + 2) / 2 = (D1 H).card / 2 + 1 by omega,
      show ((D1' H1).card + 2) / 2 = (D1' H1).card / 2 + 1 by omega, val_succ_right]
    congr 2 <;> omega
  · -- the component is longer
    have hu1 : 1 ≤ nb H u := nb_pos hxu.symm
    have hw1 : 1 ≤ nb H w := nb_pos hxw.symm
    have hu2 := hd u
    have hw2 := hd w
    have z0 : cnt (S0 \ {u, w}) K = 0 := by
      by_cases h : nb H u = 1
      · exact cnt_zero (z := w) (by simp) (by omega)
      · exact cnt_zero (z := u) (by simp) (by omega)
    have clu : ∀ z, z = u ∨ z = w → (z ∈ D1 H ↔ z ∈ D1 H1) ∧ (z ∈ D1' H ↔ z ∈ D1' H1) := by
      have key : ∀ z z' : Fin N, H.Adj x z → nb H1 z = nb H z → H1.Adj z z' → (nb H z = 1 → nb H1 z' = 2) →
          (z ∈ D1 H ↔ z ∈ D1 H1) ∧ (z ∈ D1' H ↔ z ∈ D1' H1) := by
        intro z z' c1 c2 c3 c4
        rw [mem_D1, mem_D1, mem_D1', mem_D1', c2]
        refine ⟨and_congr_right fun c => ?_, and_congr_right fun c => ?_⟩
        · constructor
          · rintro ⟨y, hy, hy'⟩
            rw [nb_one c c1.symm hy, nHx] at hy'; omega
          · rintro ⟨y, hy, hy'⟩
            rw [nb_one (c2.trans c) c3 hy, c4 c] at hy'; omega
        · exact ⟨fun _ => ⟨z', c3, c4 c⟩, fun _ => ⟨x, c1.symm, nHx⟩⟩
      rintro z (rfl | rfl)
      · exact key _ _ hxu nu1 auw fun h => by omega
      · exact key _ _ hxw nw1 auw.symm fun h => by omega
    have q1 : D1 H1 = D1 H := by
      ext z
      by_cases b1 : z = x
      · subst b1; simp [mem_D1, nx1, nHx]
      by_cases b2 : z = u ∨ z = w
      · exact (clu z b2).1.symm
      · rw [not_or] at b2; exact (cl1 z b1 b2.1 b2.2).1.symm
    have q2 : D1' H1 = D1' H := by
      ext z
      by_cases b1 : z = x
      · subst b1; simp [mem_D1', nx1, nHx]
      by_cases b2 : z = u ∨ z = w
      · exact (clu z b2).2.symm
      · rw [not_or] at b2; exact (cl1 z b1 b2.1 b2.2).2.1.symm
    obtain ⟨g1, g2, g3, g4⟩ := g
    rw [q1] at g1 g3 g4
    rw [q2] at g2 g3 g4
    refine ⟨g1, g2, classes_le hS, ?_⟩
    rw [hsplit, z0, add_zero, g4, e3]
    congr 1
    omega

end

end TwoFactorizations.Taylor
