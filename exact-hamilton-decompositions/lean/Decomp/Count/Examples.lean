module

public import Decomp.Count.Order

@[expose] public section

/-!
# Small examples

* `numDec_K4`: `K₄` has 3 decompositions (a perfect matching, and the 4-cycle of the other edges, counted once and not once for each orientation).
* `numDec_K5`: `K₅` has 6 decompositions: its 12 Hamilton cycles form 6 pairs `{C, complement of C}`.
The graphs on `v` points are coded by the binary digits of a number; the finite checks are done by the kernel (`decide +kernel`, no additional axiom).
-/

namespace Decomp.Count

open Finset Decomp

/-- The number of the edge `{x, y}`. -/
def idx {v : ℕ} (x y : Fin v) : ℕ := max x.1 y.1 * (max x.1 y.1 - 1) / 2 + min x.1 y.1

/-- The graph whose edges are the binary digits of `n`. -/
def gr (v n : ℕ) : SimpleGraph (Fin v) where
  Adj x y := x ≠ y ∧ n.testBit (idx x y) = true
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [idx, max_comm, min_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (v n : ℕ) : DecidableRel (gr v n).Adj := fun x y => inferInstanceAs (Decidable (x ≠ y ∧ n.testBit (idx x y) = true))

/-- All the degrees are equal to `d`. -/
def degs (v n d : ℕ) : Prop := ∀ x : Fin v, (univ.filter fun y => (gr v n).Adj x y).card = d

instance (v n d : ℕ) : Decidable (degs v n d) := inferInstanceAs (Decidable (∀ x : Fin v, _ = d))

/-- Two points are at distance at most two. -/
def near (v n : ℕ) : Prop := ∀ x y : Fin v, x = y ∨ (gr v n).Adj x y ∨ ∃ z, (gr v n).Adj x z ∧ (gr v n).Adj z y

instance (v n : ℕ) : Decidable (near v n) := inferInstanceAs (Decidable (∀ x y : Fin v, _))

lemma degs_iff {v n d : ℕ} : degs v n d ↔ IsRegular (gr v n) d := by
  refine forall_congr' fun x => ?_
  rw [← Set.ncard_coe_finset]
  have : ((univ.filter fun y => (gr v n).Adj x y : Finset (Fin v)) : Set (Fin v)) = (gr v n).neighborSet x := by ext y; simp
  rw [this]

lemma ham_of {v n : ℕ} [NeZero v] (h : degs v n 2) (h' : near v n) : IsHamiltonCycle (gr v n) := by
  refine ⟨⟨fun x y => ?_⟩, degs_iff.1 h⟩
  rcases h' x y with rfl | h | ⟨z, h, h''⟩
  exacts [.refl _, h.reachable, h.reachable.trans h''.reachable]

/-! ## `K₅` -/

private def a5 : Fin 10 → Fin 5 := ![0, 0, 1, 0, 1, 2, 0, 1, 2, 3]
private def b5 : Fin 10 → Fin 5 := ![1, 2, 2, 3, 3, 3, 4, 4, 4, 4]

private lemma ex5 (C : SimpleGraph (Fin 5)) : ∃ n < 1024, C = gr 5 n := by
  classical
  refine ⟨Nat.ofBits fun i : Fin 10 => decide (C.Adj (a5 i) (b5 i)), Nat.ofBits_lt_two_pow _, ?_⟩
  have h : ∀ x y : Fin 5, x ≠ y → ∃ h : idx x y < 10, (a5 ⟨idx x y, h⟩ = x ∧ b5 ⟨idx x y, h⟩ = y) ∨ (a5 ⟨idx x y, h⟩ = y ∧ b5 ⟨idx x y, h⟩ = x) := by decide +kernel
  ext x y
  by_cases c : x = y
  · subst c; simp
  · obtain ⟨h1, h2⟩ := h x y c
    have e : (gr 5 (Nat.ofBits fun i : Fin 10 => decide (C.Adj (a5 i) (b5 i)))).Adj x y ↔ C.Adj (a5 ⟨idx x y, h1⟩) (b5 ⟨idx x y, h1⟩) := by
      change (x ≠ y ∧ _) ↔ _
      rw [Nat.testBit_ofBits_lt _ _ h1]
      simp [c]
    rw [e]
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
    · rw [h2, h3, C.adj_comm]

private lemma inj5 : ∀ n < 1024, ∀ m < 1024, gr 5 n = gr 5 m → n = m := by
  intro n hn m hm h
  refine Nat.eq_of_testBit_eq fun i => ?_
  rcases lt_or_ge i 10 with hi | hi
  · have h1 : ∀ i : Fin 10, a5 i ≠ b5 i ∧ idx (a5 i) (b5 i) = i := by decide +kernel
    obtain ⟨h2, h3⟩ := h1 ⟨i, hi⟩
    have h4 : (gr 5 n).Adj (a5 ⟨i, hi⟩) (b5 ⟨i, hi⟩) ↔ (gr 5 m).Adj (a5 ⟨i, hi⟩) (b5 ⟨i, hi⟩) := by rw [h]
    change (_ ∧ _) ↔ (_ ∧ _) at h4
    rw [h3] at h4
    simp only [ne_eq, h2, not_false_eq_true, true_and] at h4
    exact Bool.eq_iff_iff.2 h4
  · have p : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right two_pos hi
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

private lemma compl5 : ∀ n < 1024, ∀ x y : Fin 5, x ≠ y → ((gr 5 (1023 - n)).Adj x y ↔ ¬ (gr 5 n).Adj x y) := by decide +kernel

private lemma good5 : ∀ n < 1024, degs 5 n 2 → near 5 n ∧ degs 5 (1023 - n) 2 := by decide +kernel

/-- The codes of the Hamilton cycles through the edge `{0, 1}`. -/
private def list5 : Finset ℕ := (range 1024).filter fun n => degs 5 n 2 ∧ n.testBit 0 = true

private lemma card5 : list5.card = 6 := by decide +kernel

private lemma bit5 : ∀ n < 1024, (1023 - n).testBit 0 = !n.testBit 0 := by decide +kernel

/-- **`K₅` has six decompositions.** -/
theorem numDec_K5 : numDec (⊤ : SimpleGraph (Fin 5)) 4 = 6 := by
  classical
  rw [← card5, numDec, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun n _ => (({gr 5 n, gr 5 (1023 - n)} : Set (SimpleGraph (Fin 5))), (⊥ : SimpleGraph (Fin 5)))) (fun n hn => ?_)
    (fun n m hn hm h => ?_) ?_
  · obtain ⟨h1, h2, h3⟩ := mem_filter.1 (mem_coe.1 hn)
    rw [mem_range] at h1
    obtain ⟨h4, h5⟩ := good5 n h1 h2
    have hc := compl5 n h1
    have ne : gr 5 n ≠ gr 5 (1023 - n) := fun e => by
      have := hc 0 1 (by decide)
      rw [← e] at this
      exact iff_not_self this
    have dj : ∀ x y, (gr 5 n).Adj x y → ¬ (gr 5 (1023 - n)).Adj x y := fun x y h => by rw [hc x y h.ne]; exact not_not.2 h
    refine ⟨?_, Set.ncard_pair ne, fun h => absurd h (by decide), fun _ => rfl, fun x y => ?_, ?_, fun _ _ _ _ _ h => h⟩
    · rintro C (rfl | rfl)
      · exact ham_of h2 h4
      · exact ham_of h5 (good5 _ (by omega) h5).1
    · by_cases c : x = y
      · subst c; simp
      · have := hc x y c
        simp only [SimpleGraph.top_adj, ne_eq, c, not_false_eq_true, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, SimpleGraph.bot_adj, or_false, true_iff]
        rw [this]; exact em _
    · rintro C (rfl | rfl) C' (rfl | rfl) x y e e'
      · rfl
      · exact absurd e' (dj x y e)
      · exact absurd e (dj x y e')
      · rfl
  · obtain ⟨h1, -, h3⟩ := mem_filter.1 (mem_coe.1 hn)
    obtain ⟨h1', -, h3'⟩ := mem_filter.1 (mem_coe.1 hm)
    rw [mem_range] at h1 h1'
    have h4 : gr 5 n ∈ ({gr 5 m, gr 5 (1023 - m)} : Set (SimpleGraph (Fin 5))) := by
      rw [← (Prod.mk.inj h).1]; exact Set.mem_insert _ _
    rcases h4 with h4 | h4
    · exact inj5 n h1 m h1' h4
    · have := inj5 n h1 _ (by omega) h4
      rw [this, bit5 m h1', h3'] at h3
      exact absurd h3 (by decide)
  · rintro ⟨S, M⟩ h
    have h : IsDec (⊤ : SimpleGraph (Fin 5)) 4 S M := h
    obtain rfl := h.matching_even (by decide)
    -- the cycle through the edge `{0, 1}`
    have h01 := (h.cover 0 1).1 (by decide)
    simp only [SimpleGraph.bot_adj, or_false] at h01
    obtain ⟨C, hC, e⟩ := h01
    obtain ⟨n, hn, rfl⟩ := ex5 C
    have h2 : degs 5 n 2 := degs_iff.2 (h.hamilton _ hC).two_neighbours
    refine ⟨n, mem_coe.2 (mem_filter.2 ⟨mem_range.2 hn, h2, e.2⟩), Prod.ext ?_ rfl⟩
    obtain ⟨C', hC', hne⟩ : ∃ C' ∈ S, C' ≠ gr 5 n := by
      by_contra c
      push Not at c
      have : S.ncard ≤ 1 := (Set.ncard_le_ncard (t := {gr 5 n}) (fun x hx => c x hx) (Set.toFinite _)).trans (Set.ncard_singleton _).le
      rw [h.card] at this
      omega
    have e2 : S = {gr 5 n, C'} := by
      symm
      refine Set.eq_of_subset_of_ncard_le ?_ (by rw [h.card, Set.ncard_pair hne.symm]) (Set.toFinite _)
      rintro x (rfl | rfl)
      exacts [hC, hC']
    have e3 : C' = gr 5 (1023 - n) := by
      ext x y
      by_cases c : x = y
      · subst c; simp
      rw [compl5 n hn x y c]
      constructor
      · intro a b
        exact hne (h.cycles_disjoint _ hC' _ hC x y a b)
      · intro b
        have a := (h.cover x y).1 c
        simp only [e2, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, SimpleGraph.bot_adj, or_false] at a
        exact a.resolve_left b
    change ({gr 5 n, gr 5 (1023 - n)} : Set _) = S
    rw [e2, e3]

/-- So `K₅` has twelve ordered decompositions, one for each Hamilton cycle. -/
theorem ordered_K5 : (ordSet (⊤ : SimpleGraph (Fin 5)) 4).ncard = 12 := by
  rw [card_ordered, numDec_K5]; rfl

/-! ## `K₄` -/

private def a4 : Fin 6 → Fin 4 := ![0, 0, 1, 0, 1, 2]
private def b4 : Fin 6 → Fin 4 := ![1, 2, 2, 3, 3, 3]

private lemma ex4 (C : SimpleGraph (Fin 4)) : ∃ n < 64, C = gr 4 n := by
  classical
  refine ⟨Nat.ofBits fun i : Fin 6 => decide (C.Adj (a4 i) (b4 i)), Nat.ofBits_lt_two_pow _, ?_⟩
  have h : ∀ x y : Fin 4, x ≠ y → ∃ h : idx x y < 6, (a4 ⟨idx x y, h⟩ = x ∧ b4 ⟨idx x y, h⟩ = y) ∨ (a4 ⟨idx x y, h⟩ = y ∧ b4 ⟨idx x y, h⟩ = x) := by decide +kernel
  ext x y
  by_cases c : x = y
  · subst c; simp
  · obtain ⟨h1, h2⟩ := h x y c
    have e : (gr 4 (Nat.ofBits fun i : Fin 6 => decide (C.Adj (a4 i) (b4 i)))).Adj x y ↔ C.Adj (a4 ⟨idx x y, h1⟩) (b4 ⟨idx x y, h1⟩) := by
      change (x ≠ y ∧ _) ↔ _
      rw [Nat.testBit_ofBits_lt _ _ h1]
      simp [c]
    rw [e]
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
    · rw [h2, h3, C.adj_comm]

private lemma inj4 : ∀ n < 64, ∀ m < 64, (∀ x y : Fin 4, (gr 4 n).Adj x y ↔ (gr 4 m).Adj x y) → n = m := by decide +kernel

private lemma compl4 : ∀ n < 64, ∀ x y : Fin 4, x ≠ y → ((gr 4 (63 - n)).Adj x y ↔ ¬ (gr 4 n).Adj x y) := by decide +kernel

private lemma good4 : ∀ n < 64, degs 4 n 1 → near 4 (63 - n) ∧ degs 4 (63 - n) 2 := by decide +kernel

/-- The codes of the perfect matchings. -/
private def list4 : Finset ℕ := (range 64).filter fun n => degs 4 n 1

private lemma card4 : list4.card = 3 := by decide +kernel

/-- **`K₄` has three decompositions.** -/
theorem numDec_K4 : numDec (⊤ : SimpleGraph (Fin 4)) 3 = 3 := by
  classical
  refine Eq.trans ?_ card4
  rw [numDec, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun n _ => (({gr 4 (63 - n)} : Set (SimpleGraph (Fin 4))), gr 4 n)) (fun n hn => ?_) (fun n m hn hm h => ?_) ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hn)
    rw [mem_range] at h1
    obtain ⟨h4, h5⟩ := good4 n h1 h2
    have hc := compl4 n h1
    refine ⟨?_, Set.ncard_singleton _, fun _ => degs_iff.1 h2, fun h => absurd h (by decide), fun x y => ?_, ?_, ?_⟩
    · rintro C rfl; exact ham_of h5 h4
    · by_cases c : x = y
      · subst c; simp
      · have := hc x y c
        simp only [SimpleGraph.top_adj, ne_eq, c, not_false_eq_true, Set.mem_singleton_iff, exists_eq_left, true_iff]
        rw [this]; exact (em _).symm
    · rintro C rfl C' rfl x y _ _; rfl
    · rintro C rfl x y e; exact (hc x y e.ne).1 e
  · have h1 := mem_range.1 (mem_filter.1 (mem_coe.1 hn)).1
    have h2 := mem_range.1 (mem_filter.1 (mem_coe.1 hm)).1
    have h3 : gr 4 n = gr 4 m := congrArg Prod.snd h
    exact inj4 n h1 m h2 fun x y => by rw [h3]
  · rintro ⟨S, M⟩ h
    have h : IsDec (⊤ : SimpleGraph (Fin 4)) 3 S M := h
    obtain ⟨n, hn, rfl⟩ := ex4 M
    refine ⟨n, mem_coe.2 (mem_filter.2 ⟨mem_range.2 hn, degs_iff.2 (h.matching_odd (by decide))⟩), Prod.ext ?_ rfl⟩
    obtain ⟨C, hC⟩ := Set.ncard_eq_one.1 (h.card.trans (by decide : 3 / 2 = 1))
    change ({gr 4 (63 - n)} : Set _) = S
    rw [hC]
    congr 1
    ext x y
    by_cases c : x = y
    · subst c; simp
    rw [compl4 n hn x y c]
    have a := (h.cover x y).1 c
    have b := h.matching_disjoint C (hC ▸ Set.mem_singleton _) x y
    simp only [hC, Set.mem_singleton_iff, exists_eq_left] at a
    exact ⟨a.resolve_right, b⟩

end Decomp.Count
