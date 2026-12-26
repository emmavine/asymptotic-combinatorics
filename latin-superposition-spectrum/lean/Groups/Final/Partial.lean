module

public import Groups.Final.Chromatic
public import Groups.Final.Prescribed
public import Groups.Final.Upper
public import Groups.Core.Main

/-!
# The number of partitions into partial transversals (theorem B of the article)

`cols L J`: the partitions into partial transversals which are numbered by `J`. Two of `n + 2` classes, and the names which the other
classes miss, can be chosen in at most `(n + 1) ^ (8 n)` ways; then the other classes form a completion.
-/

@[expose] public section

namespace Groups.PartialProof

open Finset
open scoped Classical

variable {α : Type} [Fintype α]

/-- The numbered partitions into partial transversals. -/
noncomputable def cols (L : α → α → α) (J : Type) [Fintype J] : Finset (α × α → J) :=
  univ.filter fun f => ∀ j, IsPartial L {c | f c = j}

theorem mem_cols {L : α → α → α} {J : Type} [Fintype J] {f : α × α → J} : f ∈ cols L J ↔ ∀ j, IsPartial L {c | f c = j} := by
  simp [cols]

/-- Two cells of the same class with a common name are equal. -/
theorem cols_eq {L : α → α → α} {J : Type} [Fintype J] {f : α × α → J} (h : f ∈ cols L J) {c d : α × α} (e : f c = f d) (k : Fin 3)
    (hk : nm L c k = nm L d k) : c = d :=
  (mem_cols.1 h (f d)).eq (c := c) (d := d) e rfl k hk

theorem cols_congr (L : α → α → α) {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J') : (cols L J).card = (cols L J').card := by
  refine card_equiv (Equiv.arrowCongr (Equiv.refl _) e) fun f => ?_
  rw [mem_cols, mem_cols]
  have : ∀ j, {c | (Equiv.arrowCongr (Equiv.refl _) e f) c = e j} = {c | f c = j} := fun j => by
    ext c; simp [Equiv.arrowCongr]
  constructor
  · intro h j
    rw [← e.apply_symm_apply j, this]; exact h _
  · intro h j
    rw [← this]; exact h _

/-! ## Numbered and not numbered partitions -/

theorem part_le (L : α → α → α) (m : ℕ) : numPartial L m ≤ (cols L (Fin m)).card := by
  have e : ∀ P : {P // IsPartialDecomposition L m P}, Fin m ≃ P.1 := fun P => (Finite.equivFinOfCardEq P.2.1).symm
  choose wh whm whu using fun (P : {P // IsPartialDecomposition L m P}) (c : α × α) =>
    (P.2.2.2 c).exists.imp fun T hT => (⟨hT, fun T' h => (P.2.2.2 c).unique h hT⟩ : (T ∈ P.1 ∧ c ∈ T) ∧ ∀ T', T' ∈ P.1 ∧ c ∈ T' → T' = T)
  let f : {P // IsPartialDecomposition L m P} → α × α → Fin m := fun P c => (e P).symm ⟨wh P c, (whm P c).1⟩
  have cls : ∀ P i, {c | f P c = i} = (e P i).1 := by
    intro P i
    ext c
    change (e P).symm ⟨wh P c, (whm P c).1⟩ = i ↔ _
    rw [Equiv.symm_apply_eq]
    constructor
    · intro h; rw [← h]; exact (whm P c).2
    · intro h; exact (Subtype.ext (whu P c _ ⟨(e P i).2, h⟩)).symm
  have mem : ∀ P, f P ∈ cols L (Fin m) := fun P => mem_cols.2 fun i => by rw [cls]; exact (P.2.2.1 _ (e P i).2).2
  have inj : Function.Injective fun P => (⟨f P, mem P⟩ : {f // f ∈ cols L (Fin m)}) := by
    intro P P' h
    have h : f P = f P' := congrArg Subtype.val h
    have range : ∀ P T, T ∈ P.1 ↔ ∃ i, {c | f P c = i} = T := by
      intro P T
      constructor
      · intro hT; exact ⟨(e P).symm ⟨T, hT⟩, by rw [cls, Equiv.apply_symm_apply]⟩
      · rintro ⟨i, rfl⟩; rw [cls]; exact (e P i).2
    exact Subtype.ext (Set.ext fun T => by rw [range, range, h])
  have := Nat.card_le_card_of_injective _ inj
  unfold numPartial
  rwa [Nat.card_eq_fintype_card (α := {f // f ∈ cols L (Fin m)}), Fintype.card_coe] at this

theorem cols_le (L : α → α → α) (m : ℕ) (ne : ∀ f ∈ cols L (Fin m), ∀ i, ∃ c, f c = i) :
    (cols L (Fin m)).card ≤ m ^ m * numPartial L m := by
  let cl : (α × α → Fin m) → Fin m → Set (α × α) := fun f i => {c | f c = i}
  have inj : ∀ f ∈ cols L (Fin m), Function.Injective (cl f) := by
    intro f hf i j h
    obtain ⟨c, hc⟩ := ne f hf i
    have : c ∈ cl f j := h ▸ hc
    exact hc.symm.trans this
  have num : numPartial L m = (univ.filter fun P : Set (Set (α × α)) => IsPartialDecomposition L m P).card := by
    unfold numPartial; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [num]
  refine card_le_mul_card_image_of_maps_to (f := fun f => Set.range (cl f)) (fun f hf => ?_) _ fun P hP => ?_
  · refine mem_filter.2 ⟨mem_univ _, ?_, ?_, fun c => ⟨cl f (f c), ⟨⟨_, rfl⟩, rfl⟩, ?_⟩⟩
    · rw [← Nat.card_congr (Equiv.ofInjective _ (inj f hf)), Nat.card_eq_fintype_card, Fintype.card_fin]
    · rintro T ⟨i, rfl⟩
      exact ⟨ne f hf i, mem_cols.1 hf i⟩
    · rintro T ⟨⟨i, rfl⟩, h⟩
      have h : f c = i := h
      rw [h]
  · have hP := (mem_filter.1 hP).2
    calc _ ≤ (Fintype.piFinset fun _ : Fin m => P.toFinset).card := by
          refine card_le_card_of_injOn cl (fun f hf => ?_) fun f _ g _ h => ?_
          · refine Fintype.mem_piFinset.2 fun i => Set.mem_toFinset.2 ?_
            rw [← (mem_filter.1 hf).2]; exact ⟨i, rfl⟩
          · funext c
            have : c ∈ cl g (f c) := by rw [← congrFun h (f c)]; exact (rfl : f c = f c)
            exact (this : g c = f c).symm
      _ = m ^ m := by
          rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Set.toFinset_card, ← Nat.card_eq_fintype_card, hP.1]

/-! ## `n` classes -/

/-- A Latin square as a model, without labels. -/
@[reducible] noncomputable def sq (L : α → α → α) (row : ∀ x, Function.Bijective (L x)) (col : ∀ y, Function.Bijective fun x => L x y) : Model :=
  { α := α, dα := fun a b => Classical.propDecidable (a = b), H := PUnit, L := L, π := fun _ => 0, row := row, col := col,
    hom := fun _ _ => (add_zero _).symm, fib := fun _ => by simp }

variable {L : α → α → α} (row : ∀ x, Function.Bijective (L x)) (col : ∀ y, Function.Bijective fun x => L x y)

include row col

/-- The cells which contain a name. -/
theorem cells_name (v : Name α) : (univ.filter fun c : α × α => nm L c v.1 = v.2).card = Fintype.card α := by
  have := Inst.card_con (M := sq L row col) v
  refine Eq.trans (congrArg card ?_) this
  ext c; rw [mem_filter, mem_filter]; rfl

/-- With `n` classes, all the partial transversals are transversals. -/
theorem partial_iff [Nonempty α] (P : Set (Set (α × α))) :
    IsPartialDecomposition L (Fintype.card α) P ↔ IsDecomposition L P := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun T hT => (PrescribedProof.trans_iff L T).2 fun k x => ?_, h3⟩
    choose wh whm using fun c => (h3 c).exists
    have uniq : ∀ c T, T ∈ P → c ∈ T → T = wh c := fun c T a b => (h3 c).unique ⟨a, b⟩ (whm c)
    -- the classes of the `n` cells which contain the name are different
    let S : Finset (α × α) := univ.filter fun c => nm L c k = x
    have im : (S.image wh).card = Fintype.card α := by
      rw [card_image_of_injOn, ← cells_name row col (k, x)]
      intro c hc d hd e
      have hc := (mem_filter.1 (mem_coe.1 hc)).2
      have hd := (mem_filter.1 (mem_coe.1 hd)).2
      exact (h2 _ (whm c).1).2.eq (whm c).2 (show d ∈ wh c by rw [show wh c = wh d from e]; exact (whm d).2) k (hc.trans hd.symm)
    have all : S.image wh = P.toFinset := by
      refine eq_of_subset_of_card_le (fun T h => ?_) ?_
      · obtain ⟨c, _, rfl⟩ := mem_image.1 h
        exact Set.mem_toFinset.2 (whm c).1
      · rw [im, Set.toFinset_card, ← Nat.card_eq_fintype_card, h1]
    obtain ⟨c, hc, e⟩ := mem_image.1 (all ▸ Set.mem_toFinset.2 hT)
    have hc := (mem_filter.1 hc).2
    have cT : c ∈ T := e ▸ (whm c).2
    exact ⟨c, ⟨cT, hc⟩, fun d hd => (h2 T hT).2.eq hd.1 cT k (hd.2.trans hc.symm)⟩
  · intro h
    refine ⟨?_, fun T hT => ⟨?_, fun c hc d hd ne => ?_⟩, h.2⟩
    · rw [Nat.card_eq_fintype_card]; exact UpperCor.card_decomp L P h
    · obtain ⟨c, hc, _⟩ := (h.1 T hT).1 (Classical.arbitrary α)
      exact ⟨c, hc.1⟩
    · have key := (PrescribedProof.trans_iff L T).1 (h.1 T hT)
      have : ∀ k, nm L c k ≠ nm L d k := fun k e => ne ((key k (nm L d k)).unique ⟨hc, e⟩ ⟨hd, rfl⟩)
      exact ⟨this 0, this 1, this 2⟩

theorem numPartial_eq [Nonempty α] : numPartial L (Fintype.card α) = numDecomp L := by
  unfold numPartial numDecomp
  exact Nat.card_congr (Equiv.subtypeEquivRight fun P => partial_iff row col P)

omit row col

/-! ## `n + 2` classes: the lower bound -/

theorem low {G : Type} [Group G] [Fintype G] {n : ℕ} {E : Finset (G × G)} {U : Fin n → Finset (Name G)} {last : G × G → Fin 2}
    (h : ∀ F : E → Fin n, IsCompletion (fun x y : G => x * y) E U F → ∀ c d, (latinGraph fun x y : G => x * y).Adj c d →
      ChromaticProof.glue F last c ≠ ChromaticProof.glue F last d) :
    numCompletions (fun x y : G => x * y) E U ≤ (cols (fun x y : G => x * y) (Fin n ⊕ Fin 2)).card := by
  have mem : ∀ F : {F : E → Fin n // IsCompletion (fun x y : G => x * y) E U F},
      ChromaticProof.glue F.1 last ∈ cols (fun x y : G => x * y) (Fin n ⊕ Fin 2) := fun F => mem_cols.2 fun j c hc d hd ne => by
    have key : ∀ k, nm (fun x y : G => x * y) c k ≠ nm (fun x y : G => x * y) d k := fun k e =>
      h F.1 F.2 c d ⟨ne, k, e⟩ (Eq.trans hc (Eq.symm hd))
    exact ⟨key 0, key 1, key 2⟩
  have inj : Function.Injective fun F => (⟨_, mem F⟩ : {f // f ∈ cols (fun x y : G => x * y) (Fin n ⊕ Fin 2)}) := by
    intro F F' e
    have e : ChromaticProof.glue F.1 last = ChromaticProof.glue F'.1 last := congrArg Subtype.val e
    refine Subtype.ext (funext fun c => ?_)
    have := congrFun e c.1
    unfold ChromaticProof.glue at this
    rw [dif_pos c.2, dif_pos c.2] at this
    exact Sum.inl.inj this
  have := Nat.card_le_card_of_injective _ inj
  unfold numCompletions
  rwa [Nat.card_eq_fintype_card (α := {f // f ∈ cols (fun x y : G => x * y) (Fin n ⊕ Fin 2)}), Fintype.card_coe] at this

/-- Without a transversal, none of the `n + 2` classes is empty. -/
theorem no_empty {G : Type} [Group G] [Fintype G] (ne : ∏ g : G, Abelianization.of g ≠ 1) :
    ∀ f ∈ cols (fun x y : G => x * y) (Fin (Fintype.card G + 2)), ∀ i, ∃ c, f c = i := by
  intro f hf i
  by_contra q
  push Not at q
  refine ChromaticProof.lower_two ne theoremObstruction ?_
  have col : (latinGraph fun x y : G => x * y).Coloring {j : Fin (Fintype.card G + 2) // j ≠ i} := by
    refine SimpleGraph.Coloring.mk (fun c => ⟨f c, q c⟩) fun {c d} adj e => ?_
    obtain ⟨ne', k, hk⟩ := adj
    exact ne' (cols_eq hf (congrArg Subtype.val e) k hk)
  have := col.colorable
  rwa [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, show Fintype.card G + 2 - 1 = Fintype.card G + 1 by omega]
    at this

end Groups.PartialProof
