module

public import HyperTours.Join.Cube

/-!
# `TourJoin`: path covers with the same ends in many copies are joined into a tour
(article, Lemma 9.1)
-/

@[expose] public section

open Finset

namespace HyperTours
namespace Join

/-! ## A Gray code -/

/-- A Hamiltonian path of `Q m`, as a sequence. -/
lemma exists_gray (m : ℕ) : ∃ g : Fin (2 ^ m) → Cube m, Function.Bijective g ∧
    ∀ i j : Fin (2 ^ m), j.val = i.val + 1 → (Q m).Adj (g i) (g j) := by
  rcases m with _ | n
  · refine ⟨fun _ => Fin.elim0, ⟨fun i j _ => ?_, fun x => ⟨0, Subsingleton.elim _ _⟩⟩,
      fun i j h => ?_⟩
    · apply Fin.ext
      have h1 := i.isLt
      have h2 := j.isLt
      norm_num at h1 h2
      omega
    · have := j.isLt
      norm_num at this
      omega
  · obtain ⟨a, b, p, hp, -⟩ := exists_hamPath n
    have hnd : p.support.Nodup := List.nodup_iff_count_le_one.2 fun v => (hp v).le
    have hlen : p.support.length = 2 ^ (n + 1) := by
      have h1 : p.support.toFinset = univ := by
        ext v
        simp only [List.mem_toFinset, mem_univ, iff_true]
        exact List.count_pos_iff.1 (by rw [hp v]; norm_num)
      have h2 := List.toFinset_card_of_nodup hnd
      rw [h1, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
      exact h2.symm
    have hl : p.length + 1 = 2 ^ (n + 1) := by rw [← hlen, SimpleGraph.Walk.length_support]
    have hinj : Function.Injective fun i : Fin (2 ^ (n + 1)) => p.getVert i.val := by
      intro i j h
      have hi := i.isLt
      have hj := j.isLt
      apply Fin.ext
      refine (SimpleGraph.Walk.IsPath.mk' hnd).getVert_injOn ?_ ?_ h
      · simp only [Set.mem_ofPred_eq]; omega
      · simp only [Set.mem_ofPred_eq]; omega
    refine ⟨fun i => p.getVert i.val, ?_, fun i j h => ?_⟩
    · exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
    · have hj := j.isLt
      simp only [h]
      exact p.adj_getVert_succ (by omega)

/-! ## The square `Q 2`, run through as a `4`-cycle -/

def sq : Fin 4 → Cube 2 := ![![false, false], ![true, false], ![true, true], ![false, true]]

lemma sq_bij : Function.Bijective sq := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide, by decide⟩

lemma sq_adj (i j : Fin 4) (h : j = i + 1 ∨ i = j + 1) : (Q 2).Adj (sq i) (sq j) := by
  revert i j; decide

/-! ## The special part: a tour of `Q D` times a `4`-cycle containing the edges `01` -/

section Special

variable (D : ℕ)

/-- `Q D` times the `4`-cycle. -/
def B : SimpleGraph (Cube D × Fin 4) where
  Adj x y := (x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ x.2 = y.2 + 1)) ∨ ((Q D).Adj x.1 y.1 ∧ x.2 = y.2)
  symm := ⟨fun x y h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · have : ∀ i : Fin 4, ¬ (i = i + 1 ∨ i = i + 1) := by decide
      exact this _ h
    · exact h.ne rfl⟩

variable {D}

def square (u : Cube D) : Finset (Sym2 (Cube D × Fin 4)) :=
  univ.image fun i : Fin 4 => s((u, i), (u, i + 1))

lemma mem_square {u : Cube D} {e : Sym2 (Cube D × Fin 4)} :
    e ∈ square u ↔ ∃ i : Fin 4, s((u, i), (u, i + 1)) = e := by simp [square]

lemma fst_of_mem_square {u : Cube D} {e : Sym2 (Cube D × Fin 4)} (h : e ∈ square u)
    {x : Cube D × Fin 4} (hx : x ∈ e) : x.1 = u := by
  obtain ⟨i, rfl⟩ := mem_square.1 h
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rfl

lemma squares_twoFactor :
    IsTwoFactor (B D) (univ.biUnion fun u : Cube D => square u) := by
  refine ⟨fun e he => ?_, fun x => ?_⟩
  · obtain ⟨u, -, hu⟩ := mem_biUnion.1 he
    obtain ⟨i, rfl⟩ := mem_square.1 hu
    exact Or.inl ⟨rfl, Or.inl rfl⟩
  · have h : ({e ∈ univ.biUnion fun u : Cube D => square u | x ∈ e} : Finset _)
        = {e ∈ square x.1 | x ∈ e} := by
      ext e
      simp only [mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨⟨u, hu⟩, hx⟩
        rw [fst_of_mem_square hu hx]; exact ⟨hu, hx⟩
      · rintro ⟨hu, hx⟩; exact ⟨⟨_, hu⟩, hx⟩
    rw [h]
    obtain ⟨u, i⟩ := x
    have : ({e ∈ square u | (u, i) ∈ e} : Finset _)
        = ({j : Fin 4 | i = j ∨ i = j + 1} : Finset (Fin 4)).image
            fun j => s((u, j), (u, j + 1)) := by
      ext e
      simp only [mem_filter, mem_square, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hx⟩
        refine ⟨j, ?_, rfl⟩
        simpa [Sym2.mem_iff] using hx
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, rfl⟩, by simpa [Sym2.mem_iff] using hj⟩
    rw [this, card_image_of_injective]
    · have : ∀ i : Fin 4, #{j : Fin 4 | i = j ∨ i = j + 1} = 2 := by decide
      exact this i
    · intro j k h
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact (Prod.mk.inj h1).2
      · have e1 := (Prod.mk.inj h1).2
        have e2 := (Prod.mk.inj h2).2
        have : ∀ j k : Fin 4, j = k + 1 → j + 1 = k → False := by decide
        exact (this j k e1 e2).elim

/-- The side of the square used to join the positions `k` and `k + 1` of the Gray code. -/
def side (k : ℕ) : Fin 4 := if k % 2 = 0 then 1 else 3

lemma side_ne (k : ℕ) : side (k + 1) ≠ side k ∧ side (k + 1) ≠ 0 ∧ side k ≠ 0 ∧
    side (k+1) ≠ side k + 1 ∧ side k ≠ side (k+1) + 1 := by
  unfold side
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have h' : (k + 1) % 2 = 1 := by omega
    simp only [h, h']; decide
  · have h' : (k + 1) % 2 = 0 := by omega
    simp only [h, h']; decide

lemma special_exists : ∃ C : Finset (Sym2 (Cube D × Fin 4)), IsTwoFactor (B D) C ∧
    (∀ x y, (gE C).Reachable x y) ∧ ∀ u : Cube D, s((u, (0 : Fin 4)), (u, 1)) ∈ C := by
  obtain ⟨g, hg, hadj⟩ := exists_gray D
  have hpos : 0 < 2 ^ D := Nat.two_pow_pos D
  have step : ∀ k, k < 2 ^ D → ∃ C : Finset (Sym2 (Cube D × Fin 4)), IsTwoFactor (B D) C ∧
      (∀ j : Fin (2 ^ D), j.val ≤ k → ∀ i, (gE C).Reachable (g ⟨0, hpos⟩, 0) (g j, i)) ∧
      (∀ j : Fin (2 ^ D), k < j.val → ∀ e, (∃ i, (g j, i) ∈ e) → (e ∈ C ↔ e ∈ square (g j))) ∧
      (∀ j : Fin (2 ^ D), j.val = k → s((g j, side k), (g j, side k + 1)) ∈ C) ∧
      (∀ j i, s((g j, i), (g j, i + 1)) ∈ square (g j)) ∧
      (∀ u : Cube D, s((u, (0 : Fin 4)), (u, 1)) ∈ C) := by
    have hsq : ∀ (j : Fin (2 ^ D)) (i : Fin 4), s((g j, i), (g j, i + 1)) ∈ square (g j) :=
      fun j i => mem_square.2 ⟨i, rfl⟩
    have hbase := squares_twoFactor (D := D)
    have hin : ∀ (u : Cube D) (i : Fin 4),
        s((u, i), (u, i + 1)) ∈ univ.biUnion fun u : Cube D => square u :=
      fun u i => mem_biUnion.2 ⟨u, mem_univ _, mem_square.2 ⟨i, rfl⟩⟩
    have hround : ∀ (C : Finset (Sym2 (Cube D × Fin 4))) (u : Cube D),
        (∀ i : Fin 4, s((u, i), (u, i + 1)) ∈ C) → ∀ i, (gE C).Reachable (u, 0) (u, i) := by
      intro C u h
      have one : ∀ i : Fin 4, (gE C).Reachable (u, i) (u, i + 1) := by
        intro i
        refine (gE_adj.2 ⟨h i, fun e => ?_⟩).reachable
        have : ∀ i : Fin 4, i ≠ i + 1 := by decide
        exact this i (Prod.mk.inj e).2
      have r1 : (gE C).Reachable (u, 0) (u, 1) := one 0
      have r2 : (gE C).Reachable (u, 0) (u, 2) := r1.trans (one 1)
      have r3 : (gE C).Reachable (u, 0) (u, 3) := r2.trans (one 2)
      intro i
      fin_cases i
      exacts [.rfl, r1, r2, r3]
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨_, hbase, fun j hj i => ?_, fun j _ e he => ?_, fun j _ => hin _ _, hsq,
        fun u => hin u 0⟩
      · have : j = ⟨0, hpos⟩ := Fin.ext (Nat.le_zero.1 hj)
        subst this
        exact hround _ _ (hin _) i
      · obtain ⟨i, hi⟩ := he
        constructor
        · intro h
          obtain ⟨u, -, hu⟩ := mem_biUnion.1 h
          rwa [show g j = u from fst_of_mem_square hu hi]
        · exact fun h => mem_biUnion.2 ⟨_, mem_univ _, h⟩
    | succ k ih =>
      intro hk
      obtain ⟨C, h2, hreach, hfar, hside, -, hrung⟩ := ih (by omega)
      set j0 : Fin (2 ^ D) := ⟨k, by omega⟩ with hj0
      set j1 : Fin (2 ^ D) := ⟨k + 1, hk⟩ with hj1
      have hA : (Q D).Adj (g j0) (g j1) := hadj _ _ rfl
      have hne : g j0 ≠ g j1 := hA.ne
      set p := side k with hp
      have hfar1 : ∀ i, s((g j1, i), (g j1, i + 1)) ∈ C := fun i =>
        (hfar j1 (by simp [hj1]) _ ⟨i, Sym2.mem_mk_left _ _⟩).2 (hsq _ _)
      have ha : s((g j0, p), (g j0, p + 1)) ∈ C := hside j0 rfl
      have hb : s((g j1, p), (g j1, p + 1)) ∈ C := hfar1 p
      have sep : ¬ (gE C).Reachable (g j0, p) (g j1, p) := by
        intro hr
        set S : Set (Cube D × Fin 4) := {x | ∃ j : Fin (2 ^ D), j.val ≤ k ∧ x.1 = g j} with hS
        have closed : ∀ x y, x ∈ S → (gE C).Adj x y → y ∈ S := by
          rintro x y ⟨j, hj, hx⟩ hxy
          obtain ⟨j', hj'⟩ := hg.2 y.1
          refine ⟨j', ?_, hj'.symm⟩
          by_contra hc
          have hmem := (gE_adj.1 hxy).1
          have hy : (g j', y.2) ∈ s(x, y) := by rw [hj']; exact Sym2.mem_mk_right _ _
          have := (hfar j' (not_le.1 hc) _ ⟨_, hy⟩).1 hmem
          have h1 := fst_of_mem_square this (Sym2.mem_mk_left x y)
          rw [hx] at h1
          have := hg.1 h1
          subst this
          exact hc hj
        obtain ⟨j, hj, h⟩ := mem_of_reach closed hr ⟨j0, le_rfl, rfl⟩
        have := hg.1 h
        rw [← this] at hj
        simp only [hj1] at hj
        omega
      have hab : (B D).Adj (g j0, p) (g j1, p) := Or.inr ⟨hA, rfl⟩
      have hab' : (B D).Adj (g j0, p + 1) (g j1, p + 1) := Or.inr ⟨hA, rfl⟩
      obtain ⟨sw1, sw2, sw3⟩ := switch h2 ha hb hab hab' sep
      set N := (C \ {s((g j0, p), (g j0, p + 1)), s((g j1, p), (g j1, p + 1))})
        ∪ {s((g j0, p), (g j1, p)), s((g j0, p + 1), (g j1, p + 1))} with hN
      -- edges of `C` away from the two removed ones stay
      have stay : ∀ e ∈ C, e ≠ s((g j0, p), (g j0, p + 1)) → e ≠ s((g j1, p), (g j1, p + 1)) →
          e ∈ N := fun e he h1 h2' =>
        mem_union_left _ (mem_sdiff.2 ⟨he, by simp [h1, h2']⟩)
      have edge_fst : ∀ (u v : Cube D) (i i' j j' : Fin 4), u ≠ v →
          s((u, i), (u, i')) ≠ s((v, j), (v, j')) := by
        intro u v i i' j j' huv h
        rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact huv (Prod.mk.inj h1).1
        · exact huv (Prod.mk.inj h1).1
      have edge_side : ∀ (u : Cube D) (i j : Fin 4), i ≠ j → (i ≠ j + 1 ∨ j ≠ i + 1) →
          s((u, i), (u, i + 1)) ≠ s((u, j), (u, j + 1)) := by
        intro u i j h1 h2' h
        rcases Sym2.eq_iff.1 h with ⟨e1, -⟩ | ⟨e1, e2⟩
        · exact h1 (Prod.mk.inj e1).2
        · rcases h2' with h2' | h2'
          · exact h2' (Prod.mk.inj e1).2
          · exact h2' (Prod.mk.inj e2).2.symm
      refine ⟨N, sw1, fun j hj i => ?_, fun j hj e he => ?_, fun j hj => ?_, hsq, fun u => ?_⟩
      · rcases Nat.lt_or_ge j.val (k + 1) with h | h
        · exact sw2 _ _ (hreach j (by omega) i)
        · have : j = j1 := Fin.ext (by simp only [hj1]; omega)
          subst this
          have r1 : (gE N).Reachable (g ⟨0, hpos⟩, 0) (g j1, p) :=
            (sw2 _ _ (hreach j0 le_rfl p)).trans sw3
          have r2 := sw2 _ _ (hround C (g j1) hfar1 p)
          exact r1.trans (r2.symm.trans (sw2 _ _ (hround C (g j1) hfar1 i)))
      · have hjk : k < j.val := by omega
        have h0 : g j ≠ g j0 := fun h => by
          have := congrArg Fin.val (hg.1 h); simp only [hj0] at this; omega
        have h1 : g j ≠ g j1 := fun h => by
          have := congrArg Fin.val (hg.1 h); simp only [hj1] at this; omega
        obtain ⟨i, hi⟩ := he
        have notin : ∀ v : Cube D, g j ≠ v → ∀ i1 i2 : Fin 4, e ≠ s((v, i1), (v, i2)) := by
          intro v hv i1 i2 h
          rw [h] at hi
          rcases Sym2.mem_iff.1 hi with h' | h' <;> exact hv (Prod.mk.inj h').1
        rw [← hfar j hjk e ⟨i, hi⟩]
        constructor
        · intro h
          rcases mem_union.1 h with h | h
          · exact (mem_sdiff.1 h).1
          · exfalso
            have : ∀ q : Fin 4, e ≠ s((g j0, q), (g j1, q)) := by
              intro q h'
              rw [h'] at hi
              rcases Sym2.mem_iff.1 hi with h'' | h''
              exacts [h0 (Prod.mk.inj h'').1, h1 (Prod.mk.inj h'').1]
            rcases mem_insert.1 h with h | h
            exacts [this _ h, this _ (mem_singleton.1 h)]
        · exact fun h => stay e h (notin _ h0 _ _) (notin _ h1 _ _)
      · have : j = j1 := Fin.ext (by simp only [hj1]; omega)
        subst this
        obtain ⟨n1, -, -, n4, n5⟩ := side_ne k
        refine stay _ (hfar1 _) (edge_fst _ _ _ _ _ _ hne.symm) (edge_side _ _ _ n1 (Or.inl n4))
      · obtain ⟨n1, n2, n3, -, -⟩ := side_ne k
        have h01 : s((u, (0 : Fin 4)), (u, 1)) = s((u, (0 : Fin 4)), (u, 0 + 1)) := rfl
        have key : ∀ v : Cube D, s((u, (0 : Fin 4)), (u, 1)) ≠ s((v, p), (v, p + 1)) := by
          intro v h
          by_cases huv : u = v
          · subst huv
            refine edge_side u 0 p n3.symm ?_ h
            have hpv : p = 1 ∨ p = 3 := by
              simp only [hp, side]; split_ifs <;> simp
            rcases hpv with h' | h' <;> rw [h'] <;> decide
          · exact edge_fst _ _ _ _ _ _ huv h
        exact stay _ (hrung u) (key _) (key _)
  obtain ⟨C, h2, hreach, -, -, -, hrung⟩ := step (2 ^ D - 1) (by omega)
  refine ⟨C, h2, fun x y => ?_, hrung⟩
  have all : ∀ z : Cube D × Fin 4, (gE C).Reachable (g ⟨0, hpos⟩, 0) z := by
    intro z
    obtain ⟨j, hj⟩ := hg.2 z.1
    have := hreach j (by have := j.isLt; omega) z.2
    rwa [hj] at this
  exact (all x).symm.trans (all y)

end Special

end Join
end HyperTours
