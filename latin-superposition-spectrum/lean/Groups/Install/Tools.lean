module

public import Groups.Steps

/-!
# Tools for the installation: cells and names, greedy choices with conflicts and loads
-/

@[expose] public section

namespace Groups.Inst

open Finset

/-! ## Greedy choices -/

section Greedy

variable {K B N : Type} [DecidableEq K]

open scoped Classical in
/-- A family of choices on `t`: each one is good, no two are in conflict, and each `v` is loaded at most `cap` times. -/
structure Fam (good : K → B → Prop) (conf : K → B → K → B → Prop) (inc : K → B → N → Prop) (cap : ℕ) (t : Finset K)
    (c : K → B) : Prop where
  good : ∀ k ∈ t, good k (c k)
  conf : ∀ k ∈ t, ∀ k' ∈ t, k ≠ k' → ¬conf k (c k) k' (c k')
  load : ∀ v, (t.filter fun k => inc k (c k) v).card ≤ cap

open scoped Classical in
theorem greedy_choice [Nonempty B] (s : Finset K) (good : K → B → Prop) (conf : K → B → K → B → Prop)
    (symm : ∀ k b k' b', conf k b k' b' → conf k' b' k b) (inc : K → B → N → Prop) (cap : ℕ)
    (H : ∀ k ∈ s, ∀ t ⊆ s, k ∉ t → ∀ c, Fam good conf inc cap t c →
      ∃ b, good k b ∧ (∀ k' ∈ t, ¬conf k b k' (c k')) ∧ ∀ v, inc k b v → (t.filter fun k' => inc k' (c k') v).card < cap) :
    ∃ c, Fam good conf inc cap s c := by
  suffices h : ∀ t ⊆ s, ∃ c, Fam good conf inc cap t c from h s Subset.rfl
  intro t
  induction t using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨fun _ => Classical.arbitrary B, by simp, by simp, by simp⟩
  | insert a t ha ih =>
    intro ht
    obtain ⟨c, hc⟩ := ih ((subset_insert _ _).trans ht)
    obtain ⟨b, b1, b2, b3⟩ := H a (ht (mem_insert_self _ _)) t ((subset_insert _ _).trans ht) ha c hc
    have eq : ∀ k ∈ t, Function.update c a b k = c k := fun k hk =>
      Function.update_of_ne (fun e : k = a => ha (e ▸ hk)) _ _
    refine ⟨Function.update c a b, fun k hk => ?_, fun k hk k' hk' ne => ?_, fun v => ?_⟩
    · rcases mem_insert.1 hk with e | hk
      · rw [e, Function.update_self]; exact b1
      · rw [eq k hk]; exact hc.good k hk
    · rcases mem_insert.1 hk with e | hk <;> rcases mem_insert.1 hk' with e' | hk'
      · exact absurd (e.trans e'.symm) ne
      · rw [e, Function.update_self, eq k' hk']; exact b2 k' hk'
      · rw [e', Function.update_self, eq k hk]; exact fun h => b2 k hk (symm _ _ _ _ h)
      · rw [eq k hk, eq k' hk']; exact hc.conf k hk k' hk' ne
    · have e : t.filter (fun k => inc k (Function.update c a b k) v) = t.filter fun k => inc k (c k) v :=
        filter_congr fun k hk => by rw [eq k hk]
      rw [filter_insert, e, Function.update_self]
      split_ifs with q
      · rw [card_insert_of_notMem fun h => ha (mem_filter.1 h).1]
        exact b3 v q
      · exact hc.load v

/-- Few names have a large load. -/
theorem overloaded [Fintype N] [DecidableEq N] (load : N → ℕ) {tot cap ov : ℕ} (h : ∑ v, load v ≤ tot) (hc : 0 < cap)
    (hov : tot ≤ ov * cap) : (univ.filter fun v => cap ≤ load v).card ≤ ov := by
  have h1 : (univ.filter fun v => cap ≤ load v).card * cap ≤ ∑ v, load v := by
    calc _ ≤ ∑ v ∈ univ.filter fun v => cap ≤ load v, load v := by
          rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun v hv => (mem_filter.1 hv).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  exact Nat.le_of_mul_le_mul_right (h1.trans (h.trans hov)) hc

end Greedy

/-! ## Cells and names -/

variable {M : Model}

/-- The cell `e` contains the name `v`. -/
def Con (M : Model) (e : M.Cell) (v : M.Nam) : Prop := M.na e v.1 = v.2

instance (e : M.Cell) (v : M.Nam) : Decidable (Con M e v) := by unfold Con; infer_instance

theorem con_inj {e : M.Cell} {v v' : M.Nam} (h : Con M e v) (h' : Con M e v') (k : v.1 = v'.1) : v = v' := by
  unfold Con at h h'
  refine Prod.ext k ?_
  rw [← h, ← h', k]

/-- Two different names belong to at most one cell. -/
theorem cell_ext {e e' : M.Cell} {v v' : M.Nam} (k : v.1 ≠ v'.1) (h1 : Con M e v) (h2 : Con M e v') (h3 : Con M e' v)
    (h4 : Con M e' v') : e = e' := by
  unfold Con at *
  have a := h1.trans h3.symm
  have b := h2.trans h4.symm
  obtain ⟨x, y⟩ := e
  obtain ⟨x', y'⟩ := e'
  obtain ⟨i, _⟩ := v
  obtain ⟨j, _⟩ := v'
  have r := (M.row x).1
  have c := (M.col y).1
  fin_cases i <;> fin_cases j <;> simp [nm] at a b k ⊢ <;> try exact ⟨a, b⟩
  · subst a; exact ⟨rfl, r b⟩
  · exact ⟨b, a⟩
  · subst a; exact ⟨c b, rfl⟩
  · subst b; exact ⟨rfl, r a⟩
  · subst b; exact ⟨c a, rfl⟩

/-- Each name belongs to `n` cells. -/
theorem card_con (v : M.Nam) : (univ.filter fun e : M.Cell => Con M e v).card = M.n := by
  have key : ∀ f : M.α → M.Cell, Function.Injective f → (∀ e, Con M e v ↔ ∃ x, f x = e) →
      (univ.filter fun e : M.Cell => Con M e v).card = M.n := by
    intro f hf h
    have : (univ.filter fun e : M.Cell => Con M e v) = univ.image f := by
      ext e; simp [h]
    rw [this, card_image_of_injective _ hf, card_univ]
  obtain ⟨i, x⟩ := v
  fin_cases i
  · refine key (fun y => (x, y)) (fun a b h => (Prod.ext_iff.1 h).2) fun e => ?_
    simp only [Con, nm]
    exact ⟨fun h => ⟨e.2, Prod.ext h.symm rfl⟩, fun ⟨y, h⟩ => by rw [← h]; rfl⟩
  · refine key (fun y => (y, x)) (fun a b h => (Prod.ext_iff.1 h).1) fun e => ?_
    simp only [Con, nm]
    exact ⟨fun h => ⟨e.1, Prod.ext rfl h.symm⟩, fun ⟨y, h⟩ => by rw [← h]; rfl⟩
  · refine key (fun y => (y, (Equiv.ofBijective _ (M.row y)).symm x)) (fun a b h => (Prod.ext_iff.1 h).1) fun e => ?_
    simp only [Con, nm]
    constructor
    · intro h
      refine ⟨e.1, Prod.ext rfl ?_⟩
      change (Equiv.ofBijective _ (M.row e.1)).symm x = e.2
      rw [Equiv.symm_apply_eq]; exact h.symm
    · rintro ⟨y, rfl⟩
      exact (Equiv.ofBijective _ (M.row y)).apply_symm_apply x

theorem deg_eq (Q : Finset M.Cell) (v : M.Nam) : M.deg Q v = ∑ e ∈ Q, if Con M e v then 1 else 0 := by
  unfold Model.deg Con; rw [card_filter]

theorem deg_ne {Q : Finset M.Cell} {v : M.Nam} : M.deg Q v ≠ 0 ↔ ∃ e ∈ Q, Con M e v := by
  unfold Model.deg
  rw [← Nat.pos_iff_ne_zero, card_pos]
  constructor
  · rintro ⟨e, he⟩; exact ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2⟩
  · rintro ⟨e, he, h⟩; exact ⟨e, mem_filter.2 ⟨he, h⟩⟩

theorem deg_union {Q Q' : Finset M.Cell} (h : Disjoint Q Q') (v : M.Nam) : M.deg (Q ∪ Q') v = M.deg Q v + M.deg Q' v := by
  rw [deg_eq, deg_eq, deg_eq, sum_union h]

theorem deg_mono {Q Q' : Finset M.Cell} (h : Q ⊆ Q') (v : M.Nam) : M.deg Q v ≤ M.deg Q' v :=
  card_le_card (filter_subset_filter _ h)

/-- Two cells of a matching with a common name are equal. -/
theorem matching_eq {Q : Finset M.Cell} (h : M.Matching Q) {e e' : M.Cell} (he : e ∈ Q) (he' : e' ∈ Q) {v : M.Nam}
    (h1 : Con M e v) (h2 : Con M e' v) : e = e' :=
  card_le_one.1 (h v) e (mem_filter.2 ⟨he, h1⟩) e' (mem_filter.2 ⟨he', h2⟩)

/-- The cells through `x` which contain another name of `V`. -/
theorem card_through (x : M.Nam) (V : Finset M.Nam) :
    (univ.filter fun e : M.Cell => Con M e x ∧ ∃ v ∈ V, v.1 ≠ x.1 ∧ Con M e v).card ≤ V.card := by
  classical
  have : (univ.filter fun e : M.Cell => Con M e x ∧ ∃ v ∈ V, v.1 ≠ x.1 ∧ Con M e v) ⊆
      V.biUnion fun v => univ.filter fun e : M.Cell => Con M e x ∧ v.1 ≠ x.1 ∧ Con M e v := by
    intro e he
    obtain ⟨h1, v, hv, h2, h3⟩ := (mem_filter.1 he).2
    exact mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨mem_univ _, h1, h2, h3⟩⟩
  refine (card_le_card this).trans (card_biUnion_le.trans ?_)
  rw [card_eq_sum_ones]
  refine sum_le_sum fun v _ => card_le_one.2 fun e he e' he' => ?_
  obtain ⟨a1, a2, a3⟩ := (mem_filter.1 he).2
  obtain ⟨b1, _, b3⟩ := (mem_filter.1 he').2
  exact cell_ext a2 a3 a1 b3 b1

/-- A cell has three names. -/
theorem card_names (e : M.Cell) : (univ.filter fun v : M.Nam => Con M e v).card = 3 := by
  have : (univ.filter fun v : M.Nam => Con M e v) = univ.image fun k => (k, M.na e k) := by
    ext v
    constructor
    · intro h
      exact mem_image.2 ⟨v.1, mem_univ _, Prod.ext rfl (mem_filter.1 h).2⟩
    · intro h
      obtain ⟨k, _, rfl⟩ := mem_image.1 h
      exact mem_filter.2 ⟨mem_univ _, rfl⟩
  rw [this, card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1, card_univ, Fintype.card_fin]

/-- Apart from a given name, a cell has two names. -/
theorem card_others {e : M.Cell} {x : M.Nam} (h : Con M e x) :
    (univ.filter fun v : M.Nam => v.1 ≠ x.1 ∧ Con M e v).card = 2 := by
  have : (univ.filter fun v : M.Nam => v.1 ≠ x.1 ∧ Con M e v) = (univ.filter fun v : M.Nam => Con M e v).erase x := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    exact ⟨fun ⟨a, b⟩ => ⟨fun q => a (by rw [q]), b⟩, fun ⟨a, b⟩ => ⟨fun q => a (con_inj b h q), b⟩⟩
  rw [this, card_erase_of_mem (mem_filter.2 ⟨mem_univ _, h⟩), card_names]

end Groups.Inst
