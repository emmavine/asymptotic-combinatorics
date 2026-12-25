module

public import IndepGray.Counterexample.Count

/-!
# The graph

`n + 1` groups of type A (four left vertices, four right vertices, one private vertex, forming a
clique), `5 (n + 1)` groups of type B (five left vertices, five right vertices, a clique), and an
auxiliary graph on five vertices.  An arrow from a group to another one joins the left side of
the first to the right side of the second.
-/

@[expose] public section

namespace IndepGray

open Finset

/-- Vertices of a type A group. -/
inductive VA | l (k : Fin 4) | r (k : Fin 4) | p
  deriving DecidableEq, Fintype

/-- Vertices of a type B group. -/
inductive VB | l (k : Fin 5) | r (k : Fin 5)
  deriving DecidableEq, Fintype

abbrev A (n : ℕ) := Fin (n + 1)
abbrev B (n : ℕ) := A n × Fin 5

/-- All vertices. -/
inductive Vtx (n : ℕ) | a (i : A n) (v : VA) | b (j : B n) (v : VB) | g (c : Fin 5)
  deriving DecidableEq, Fintype

/-- The random choices: seven permutations of the B groups (numbers 0 to 4 for the arrows between
B groups, 5 for the arrows from A to B, 6 for the arrows from B to A), and a permutation of the
places of the A groups. -/
abbrev Om (n : ℕ) := (Fin 7 → Equiv.Perm (B n)) × Equiv.Perm (A n × Fin 4)

/-- The auxiliary graph: the path `0 1 2` and the triangle `2 3 4`. -/
def gad (c d : Fin 5) : Bool :=
  (c, d) ∈ [((0 : Fin 5), (1 : Fin 5)), (1, 2), (2, 3), (3, 4), (2, 4)]

/-- One orientation of the adjacency relation. -/
def Rel {n : ℕ} (ω : Om n) : Vtx n → Vtx n → Prop
  | .a i v, .a i' v' => (i = i' ∧ v ≠ v') ∨
      ∃ k k', v = .l k ∧ v' = .r k' ∧ (i' = i + 1 ∨ (ω.2 (i, k) = (i', k') ∧ i' ≠ 0))
  | .a i v, .b j v' => ∃ k k', v = .l k ∧ v' = .r k' ∧ ∃ c, ω.1 5 (i, c) = j
  | .b j v, .a i v' => ∃ k k', v = .l k ∧ v' = .r k' ∧ ∃ c, ω.1 6 (i, c) = j
  | .b j v, .b j' v' => (j = j' ∧ v ≠ v') ∨
      ∃ k k', v = .l k ∧ v' = .r k' ∧ ∃ c : Fin 5, ω.1 (c.castLE (by norm_num)) j = j'
  | .a i v, .g c => i = 0 ∧ c = 0 ∧ ∃ k, v = .r k
  | .g c, .g c' => gad c c' = true
  | .b _ _, .g _ => False
  | .g _, .a _ _ => False
  | .g _, .b _ _ => False

/-- The graph. -/
def H {n : ℕ} (ω : Om n) : SimpleGraph (Vtx n) := SimpleGraph.fromRel (Rel ω)

theorem H_adj {n : ℕ} (ω : Om n) (v w : Vtx n) :
    (H ω).Adj v w ↔ v ≠ w ∧ (Rel ω v w ∨ Rel ω w v) := SimpleGraph.fromRel_adj _ _ _

/-! ### Number of vertices -/

/-- The vertices as a sum type. -/
def vtxEquiv (n : ℕ) : Vtx n ≃ (A n × VA) ⊕ (B n × VB) ⊕ Fin 5 where
  toFun
    | .a i v => .inl (i, v)
    | .b j v => .inr (.inl (j, v))
    | .g c => .inr (.inr c)
  invFun
    | .inl (i, v) => .a i v
    | .inr (.inl (j, v)) => .b j v
    | .inr (.inr c) => .g c
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨i, v⟩ | ⟨j, v⟩ | c <;> rfl

theorem card_VA : Fintype.card VA = 9 := by decide
theorem card_VB : Fintype.card VB = 10 := by decide

theorem card_Vtx (n : ℕ) : Fintype.card (Vtx n) = 59 * (n + 1) + 5 := by
  rw [Fintype.card_congr (vtxEquiv n), Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod, card_VA, card_VB]
  simp only [Fintype.card_fin]; ring

@[to_additive]
theorem prod_vtx {M : Type*} [CommMonoid M] {n : ℕ} (φ : Vtx n → M) :
    ∏ v, φ v = (∏ i, ∏ v, φ (.a i v)) * ((∏ j, ∏ v, φ (.b j v)) * ∏ c, φ (.g c)) := by
  rw [← (vtxEquiv n).symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fintype.prod_prod_type, Fintype.prod_prod_type]
  rfl

/-! ### Degrees -/

section Degree

variable {n : ℕ} (ω : Om n)

/-- A finite set containing all neighbours. -/
def nbr : Vtx n → Finset (Vtx n)
  | .a i (.l k) => (univ.erase (VA.l k)).image (Vtx.a i) ∪
      (univ.image (fun k' : Fin 4 => Vtx.a (i + 1) (.r k')) ∪
      (univ.image (fun x : Fin 5 × Fin 5 => Vtx.b (ω.1 5 (i, x.1)) (.r x.2)) ∪
      {Vtx.a (ω.2 (i, k)).1 (.r (ω.2 (i, k)).2)}))
  | .a i (.r k) => (univ.erase (VA.r k)).image (Vtx.a i) ∪
      (univ.image (fun k' : Fin 4 => Vtx.a (i - 1) (.l k')) ∪
      (univ.image (fun x : Fin 5 × Fin 5 => Vtx.b (ω.1 6 (i, x.1)) (.l x.2)) ∪
      {if i = 0 then Vtx.g 0 else Vtx.a (ω.2.symm (i, k)).1 (.l (ω.2.symm (i, k)).2)}))
  | .a i .p => (univ.erase VA.p).image (Vtx.a i)
  | .b j (.l k) => (univ.erase (VB.l k)).image (Vtx.b j) ∪
      (univ.image (fun k' : Fin 4 => Vtx.a ((ω.1 6).symm j).1 (.r k')) ∪
      univ.image (fun x : Fin 5 × Fin 5 => Vtx.b (ω.1 (x.1.castLE (by norm_num)) j) (.r x.2)))
  | .b j (.r k) => (univ.erase (VB.r k)).image (Vtx.b j) ∪
      (univ.image (fun k' : Fin 4 => Vtx.a ((ω.1 5).symm j).1 (.l k')) ∪
      univ.image (fun x : Fin 5 × Fin 5 =>
        Vtx.b ((ω.1 (x.1.castLE (by norm_num))).symm j) (.l x.2)))
  | .g _ => univ.image (Vtx.g (n := n)) ∪ univ.image (fun k' : Fin 4 => Vtx.a 0 (.r k'))

theorem card_nbr (v : Vtx n) : (nbr ω v).card ≤ 38 := by
  have eA : ∀ v : VA, (univ.erase v).card = 8 := by decide
  have eB : ∀ v : VB, (univ.erase v).card = 9 := by decide
  have i4 : ∀ f : Fin 4 → Vtx n, (univ.image f).card ≤ 4 := fun f => by
    simpa using card_image_le (s := (univ : Finset (Fin 4))) (f := f)
  have i25 : ∀ f : Fin 5 × Fin 5 → Vtx n, (univ.image f).card ≤ 25 := fun f => by
    simpa using card_image_le (s := (univ : Finset (Fin 5 × Fin 5))) (f := f)
  have iA : ∀ i (v : VA), ((univ.erase v).image (Vtx.a (n := n) i)).card ≤ 8 := fun i v =>
    card_image_le.trans (eA v).le
  have iB : ∀ j (v : VB), ((univ.erase v).image (Vtx.b (n := n) j)).card ≤ 9 := fun j v =>
    card_image_le.trans (eB v).le
  rcases v with ⟨i, k | k | _⟩ | ⟨j, k | k⟩ | c
  · exact (card_union_le _ _).trans (add_le_add (iA _ _) ((card_union_le _ _).trans
      (add_le_add (i4 _) ((card_union_le _ _).trans (add_le_add (i25 _) (card_singleton _).le)))))
  · exact (card_union_le _ _).trans (add_le_add (iA _ _) ((card_union_le _ _).trans
      (add_le_add (i4 _) ((card_union_le _ _).trans (add_le_add (i25 _) (card_singleton _).le)))))
  · exact (iA _ _).trans (by norm_num)
  · exact (card_union_le _ _).trans (add_le_add (iB _ _) ((card_union_le _ _).trans
      (add_le_add (i4 _) (i25 _))))
  · exact (card_union_le _ _).trans (add_le_add (iB _ _) ((card_union_le _ _).trans
      (add_le_add (i4 _) (i25 _))))
  · refine ((card_union_le _ _).trans (add_le_add card_image_le (i4 _))).trans ?_
    simp

theorem mem_nbr {v w : Vtx n} (h : (H ω).Adj v w) : w ∈ nbr ω v := by
  rw [H_adj] at h
  obtain ⟨hne, h⟩ := h
  rcases v with ⟨i, v⟩ | ⟨j, v⟩ | c <;> rcases w with ⟨i', w⟩ | ⟨j', w⟩ | c' <;>
    simp only [Rel, or_false, false_or] at h
  · -- A, A
    rcases h with (⟨rfl, h⟩ | ⟨k, k', rfl, rfl, h⟩) | (⟨rfl, h⟩ | ⟨k, k', rfl, rfl, h⟩)
    · rcases v with k | k | _ <;> simp [nbr, h.symm]
    · rcases h with rfl | ⟨h, -⟩
      · simp [nbr]
      · simp [nbr, h]
    · rcases v with k | k | _ <;> simp [nbr, h]
    · rcases h with rfl | ⟨h, h0⟩
      · simp [nbr]
      · have : ω.2.symm (i, k') = (i', k) := by rw [Equiv.symm_apply_eq, h]
        simp [nbr, h0, this]
  · -- A, B
    rcases h with ⟨k, k', rfl, rfl, c, rfl⟩ | ⟨k, k', rfl, rfl, c, rfl⟩
    · simp only [nbr, mem_union, mem_image, mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inl ⟨(c, k'), rfl⟩))
    · simp only [nbr, mem_union, mem_image, mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inl ⟨(c, k), rfl⟩))
  · -- A, auxiliary
    obtain ⟨rfl, rfl, k, rfl⟩ := h
    simp [nbr]
  · -- B, A
    rcases h with ⟨k, k', rfl, rfl, c, rfl⟩ | ⟨k, k', rfl, rfl, c, rfl⟩ <;> simp [nbr]
  · -- B, B
    rcases h with (⟨rfl, h⟩ | ⟨k, k', rfl, rfl, c, rfl⟩) | (⟨rfl, h⟩ | ⟨k, k', rfl, rfl, c, rfl⟩)
    · rcases v with k | k <;> simp [nbr, h.symm]
    · simp only [nbr, mem_union, mem_image, mem_univ, true_and]
      exact Or.inr (Or.inr ⟨(c, k'), rfl⟩)
    · rcases v with k | k <;> simp [nbr, h]
    · simp only [nbr, mem_union, mem_image, mem_univ, true_and]
      exact Or.inr (Or.inr ⟨(c, k), by simp⟩)
  · -- auxiliary, A
    obtain ⟨rfl, rfl, k, rfl⟩ := h
    simp [nbr]
  · simp [nbr]

theorem degree_le (v : Vtx n) [Fintype ((H ω).neighborSet v)] : (H ω).degree v ≤ 38 := by
  refine le_trans (card_le_card fun w hw => ?_) (card_nbr ω v)
  exact mem_nbr ω ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)

end Degree

/-! ### Connectedness -/

theorem connected {n : ℕ} (ω : Om n) : (H ω).Connected := by
  have same : ∀ i v v', (H ω).Reachable (.a i v) (.a i v') := by
    intro i v v'
    by_cases h : v = v'
    · subst h; exact .refl _
    · refine SimpleGraph.Adj.reachable ((H_adj ω _ _).2 ⟨by simpa using h, Or.inl ?_⟩)
      exact Or.inl ⟨rfl, h⟩
  have sameB : ∀ j v v', (H ω).Reachable (.b j v) (.b j v') := by
    intro j v v'
    by_cases h : v = v'
    · subst h; exact .refl _
    · refine SimpleGraph.Adj.reachable ((H_adj ω _ _).2 ⟨by simpa using h, Or.inl ?_⟩)
      exact Or.inl ⟨rfl, h⟩
  have next : ∀ i v v', (H ω).Reachable (.a i v) (.a (i + 1) v') := by
    intro i v v'
    refine ((same i v (.l 0)).trans (SimpleGraph.Adj.reachable
      ((H_adj ω (.a i (.l 0)) (.a (i + 1) (.r 0))).2 ⟨by simp, Or.inl ?_⟩))).trans
      (same (i + 1) (.r 0) v')
    exact Or.inr ⟨0, 0, rfl, rfl, Or.inl rfl⟩
  have all : ∀ i v, (H ω).Reachable (.a 0 .p) (.a i v) := by
    intro i
    induction i using Fin.induction with
    | zero => exact fun v => same 0 _ _
    | succ i ih =>
      intro v
      have := (ih .p).trans (next i.castSucc .p v)
      rwa [Fin.coeSucc_eq_succ] at this
  have allB : ∀ j v, (H ω).Reachable (.a 0 .p) (.b j v) := by
    intro j v
    refine ((all ((ω.1 5).symm j).1 (.l 0)).trans (SimpleGraph.Adj.reachable
      ((H_adj ω (.a ((ω.1 5).symm j).1 (.l 0)) (.b j (.r 0))).2 ⟨by simp, Or.inl ?_⟩))).trans
      (sameB j (.r 0) v)
    exact ⟨0, 0, rfl, rfl, ((ω.1 5).symm j).2, by simp⟩
  have gg : ∀ c d : Fin 5, gad c d = true → (H ω).Reachable (.g c) (.g d) := by
    intro c d h
    have hne : ∀ c d : Fin 5, gad c d = true → c ≠ d := by decide
    exact SimpleGraph.Adj.reachable
      ((H_adj ω _ _).2 ⟨fun e => hne c d h (Vtx.g.inj e), Or.inl h⟩)
  have g0 : (H ω).Reachable (.a 0 .p) (.g 0) :=
    (all 0 (.r 0)).trans (SimpleGraph.Adj.reachable
      ((H_adj ω (.a 0 (.r 0)) (.g 0)).2 ⟨by simp, Or.inl ⟨rfl, rfl, 0, rfl⟩⟩))
  have g1 := g0.trans (gg 0 1 (by decide))
  have g2 := g1.trans (gg 1 2 (by decide))
  have allG : ∀ c, (H ω).Reachable (.a 0 .p) (.g c) := by
    intro c
    fin_cases c
    · exact g0
    · exact g1
    · exact g2
    · exact g2.trans (gg 2 3 (by decide))
    · exact g2.trans (gg 2 4 (by decide))
  have : Nonempty (Vtx n) := ⟨.a 0 .p⟩
  refine SimpleGraph.Connected.mk fun v w => ?_
  have root : ∀ v, (H ω).Reachable (.a 0 .p) v := by
    rintro (⟨i, v⟩ | ⟨j, v⟩ | c)
    exacts [all i v, allB j v, allG c]
  exact (root v).symm.trans (root w)

end IndepGray
