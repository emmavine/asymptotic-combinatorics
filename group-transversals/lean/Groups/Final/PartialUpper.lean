module

public import Groups.Final.Partial

/-!
# Partitions into `n + 2` partial transversals: the upper bound

The two last classes (for each row and each of them, at most one column) and, for each name, the classes among the `n` first ones
which miss it (at most two) are the *key* of a partition. There are at most `(n + 1) ^ (8 n)` keys. The partitions with a given key
are completions of the same cells with the same gaps.
-/

@[expose] public section

namespace Groups.PartialProof

open Finset
open scoped Classical

variable {α : Type} [Fintype α] {L : α → α → α} {n : ℕ}

/-- The sets of at most two classes. -/
abbrev Two (n : ℕ) := {S : Finset (Fin n) // S.card ≤ 2}

abbrev KeyT (α : Type) (n : ℕ) := (α × Fin 2 → Option α) × (Name α → Two n)

/-- The column of the cell of the row `x` in the last class `j`. -/
noncomputable def last (f : α × α → Fin n ⊕ Fin 2) (p : α × Fin 2) : Option α :=
  if h : ∃ y, f (p.1, y) = .inr p.2 then some h.choose else none

/-- The classes which miss the name `v`. -/
noncomputable def missed (L : α → α → α) (f : α × α → Fin n ⊕ Fin 2) (v : Name α) : Finset (Fin n) :=
  univ.filter fun i => ∀ c, nm L c v.1 = v.2 → f c ≠ .inl i

noncomputable def key (L : α → α → α) (f : α × α → Fin n ⊕ Fin 2) : KeyT α n :=
  (last f, fun v => if h : (missed L f v).card ≤ 2 then ⟨missed L f v, h⟩ else ⟨∅, by simp⟩)

/-- The cells of the first classes. -/
noncomputable def EK (t : KeyT α n) : Finset (α × α) := univ.filter fun c => ∀ j, t.1 (c.1, j) ≠ some c.2

/-- The names which are missed by the class `i`. -/
noncomputable def UK (t : KeyT α n) (i : Fin n) : Finset (Name α) := univ.filter fun v => i ∈ (t.2 v).1

theorem last_iff {f : α × α → Fin n ⊕ Fin 2} (hf : f ∈ cols L (Fin n ⊕ Fin 2)) (c : α × α) (j : Fin 2) :
    last f (c.1, j) = some c.2 ↔ f c = .inr j := by
  unfold last
  constructor
  · intro h
    split_ifs at h with q
    have e := q.choose_spec
    rw [Option.some.inj h] at e
    exact e
  · intro h
    have q : ∃ y, f (c.1, y) = .inr j := ⟨c.2, h⟩
    rw [dif_pos q]
    have e := cols_eq hf (c := (c.1, q.choose)) (d := c) (q.choose_spec.trans h.symm) 0 rfl
    exact congrArg some (congrArg Prod.snd e)

theorem mem_EK {f : α × α → Fin n ⊕ Fin 2} (hf : f ∈ cols L (Fin n ⊕ Fin 2)) {c : α × α} :
    c ∈ EK (key L f) ↔ ∃ i, f c = .inl i := by
  unfold EK key
  rw [mem_filter]
  simp only [mem_univ, true_and]
  constructor
  · intro h
    rcases e : f c with i | j
    · exact ⟨i, rfl⟩
    · exact absurd ((last_iff hf c j).2 e) (h j)
  · rintro ⟨i, e⟩ j h
    rw [(last_iff hf c j).1 h] at e
    exact absurd e (by simp)

variable (row : ∀ x, Function.Bijective (L x)) (col : ∀ y, Function.Bijective fun x => L x y)

include row col

theorem missed_card (hn : Fintype.card α = n) {f : α × α → Fin n ⊕ Fin 2} (hf : f ∈ cols L (Fin n ⊕ Fin 2)) (v : Name α) :
    (missed L f v).card ≤ 2 := by
  set S : Finset (α × α) := univ.filter fun c => nm L c v.1 = v.2 with hS
  have im : (S.image f).card = n := by
    rw [card_image_of_injOn, hS, cells_name row col v, hn]
    intro c hc d hd e
    exact cols_eq hf e v.1 ((mem_filter.1 (mem_coe.1 hc)).2.trans (mem_filter.1 (mem_coe.1 hd)).2.symm)
  have dis : Disjoint (S.image f) ((missed L f v).image Sum.inl) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    obtain ⟨i, hi, e⟩ := mem_image.1 hx'
    exact (mem_filter.1 hi).2 c (mem_filter.1 hc).2 e.symm
  have := card_le_univ (S.image f ∪ (missed L f v).image Sum.inl)
  rw [card_union_of_disjoint dis, im, card_image_of_injective _ Sum.inl_injective, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at this
  omega

theorem mem_UK (hn : Fintype.card α = n) {f : α × α → Fin n ⊕ Fin 2} (hf : f ∈ cols L (Fin n ⊕ Fin 2)) {i : Fin n} {v : Name α} :
    v ∈ UK (key L f) i ↔ ∀ c, nm L c v.1 = v.2 → f c ≠ .inl i := by
  unfold UK key
  rw [mem_filter]
  simp only [mem_univ, true_and]
  rw [dif_pos (missed_card row col hn hf v)]
  simp [missed]

/-- The first classes of a partition. -/
noncomputable def first (z : Fin n) (E : Finset (α × α)) (f : α × α → Fin n ⊕ Fin 2) (c : E) : Fin n := Sum.elim id (fun _ => z) (f c.1)

omit row col in
theorem first_iff (z : Fin n) {f : α × α → Fin n ⊕ Fin 2} (hf : f ∈ cols L (Fin n ⊕ Fin 2)) (c : EK (key L f)) (i : Fin n) :
    first z _ f c = i ↔ f c.1 = .inl i := by
  obtain ⟨j, e⟩ := (mem_EK hf).1 c.2
  unfold first
  rw [e]; simp

theorem first_completion (hn : Fintype.card α = n) (z : Fin n) {f : α × α → Fin n ⊕ Fin 2} (hf : f ∈ cols L (Fin n ⊕ Fin 2)) :
    IsCompletion L (EK (key L f)) (UK (key L f)) (first z _ f) := by
  intro i v
  constructor
  · intro hv
    rw [mem_UK row col hn hf] at hv
    push Not at hv
    obtain ⟨c, h1, h2⟩ := hv
    refine ⟨⟨c, (mem_EK hf).2 ⟨i, h2⟩⟩, ⟨(first_iff z hf _ i).2 h2, h1⟩, fun d hd => Subtype.ext ?_⟩
    exact cols_eq hf (((first_iff z hf d i).1 hd.1).trans h2.symm) v.1 (hd.2.trans h1.symm)
  · intro hv c hc e
    exact (mem_UK row col hn hf).1 hv c.1 e ((first_iff z hf c i).1 hc)

/-- The partitions with the key `t`. -/
theorem fiber_le (hn : Fintype.card α = n) (z : Fin n) (t : KeyT α n) :
    ((cols L (Fin n ⊕ Fin 2)).filter fun f => key L f = t).card ≤ numCompletions L (EK t) (UK t) := by
  have num : numCompletions L (EK t) (UK t) = (univ.filter fun g : EK t → Fin n => IsCompletion L (EK t) (UK t) g).card := by
    unfold numCompletions
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [num]
  refine card_le_card_of_injOn (first z (EK t)) (fun f hf => ?_) fun f hf g hg e => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hf
    subst h2
    exact mem_filter.2 ⟨mem_univ _, first_completion row col hn z h1⟩
  · obtain ⟨f1, f2⟩ := mem_filter.1 (mem_coe.1 hf)
    obtain ⟨g1, g2⟩ := mem_filter.1 (mem_coe.1 hg)
    funext c
    by_cases hc : c ∈ EK t
    · have a : c ∈ EK (key L f) := by rw [f2]; exact hc
      have b : c ∈ EK (key L g) := by rw [g2]; exact hc
      obtain ⟨i, hi⟩ := (mem_EK f1).1 a
      obtain ⟨j, hj⟩ := (mem_EK g1).1 b
      have e := congrFun e ⟨c, hc⟩
      unfold first at e
      rw [hi, hj] at e
      rw [hi, hj]; exact congrArg _ e
    · have h : ¬∃ i, f c = .inl i := fun q => hc (by rw [← f2]; exact (mem_EK f1).2 q)
      rcases q : f c with i | j
      · exact absurd ⟨i, q⟩ h
      · have a := (last_iff f1 c j).2 q
        have k : last f = last g := congrArg Prod.fst (f2.trans g2.symm)
        rw [k] at a
        exact ((last_iff g1 c j).1 a).symm

/-- A name belongs to at most two cells of the last classes. -/
theorem out_le {f : α × α → Fin n ⊕ Fin 2} (hf : f ∈ cols L (Fin n ⊕ Fin 2)) (v : Name α) :
    (sq L row col).deg (EK (key L f))ᶜ v ≤ 2 := by
  have sub : ∀ c ∈ ((EK (key L f))ᶜ).filter (fun c => nm L c v.1 = v.2), ∃ j : Fin 2, f c = .inr j := by
    intro c hc
    have h : c ∉ EK (key L f) := mem_compl.1 (mem_filter.1 hc).1
    rcases q : f c with i | j
    · exact absurd ((mem_EK hf).2 ⟨i, q⟩) h
    · exact ⟨j, rfl⟩
  have le : (((EK (key L f))ᶜ).filter (fun c => nm L c v.1 = v.2)).card ≤ ((univ : Finset (Fin 2)).image (Sum.inr : Fin 2 → Fin n ⊕ Fin 2)).card := by
    refine card_le_card_of_injOn f (fun c hc => ?_) fun c hc d hd e => ?_
    · obtain ⟨j, hj⟩ := sub c hc
      exact mem_coe.2 (mem_image.2 ⟨j, mem_univ _, hj.symm⟩)
    · exact cols_eq hf e v.1 ((mem_filter.1 (mem_coe.1 hc)).2.trans (mem_filter.1 (mem_coe.1 hd)).2.symm)
  refine le_trans (le_of_eq ?_) (le.trans (card_image_le.trans (by rw [card_univ, Fintype.card_fin])))
  unfold Model.deg
  refine congrArg card ?_
  ext c
  constructor <;> intro h <;>
    exact mem_filter.2 ⟨mem_compl.2 (mem_compl.1 (mem_filter.1 h).1), (mem_filter.1 h).2⟩

omit row col in
theorem card_keys (hn : Fintype.card α = n) : Fintype.card (KeyT α n) ≤ (n + 1) ^ (8 * n) := by
  have two : Fintype.card (Two n) ≤ (n + 1) ^ 2 := by
    rw [Fintype.card_subtype]
    have := Cor.subsets_le (univ : Finset (Fin n)) 2
    rw [card_univ, Fintype.card_fin] at this
    refine le_trans (le_of_eq (congrArg card ?_)) this
    ext S; simp
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, hn]
  calc (n + 1) ^ (n * 2) * Fintype.card (Two n) ^ (3 * n) ≤ (n + 1) ^ (n * 2) * ((n + 1) ^ 2) ^ (3 * n) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left two _)
    _ = (n + 1) ^ (8 * n) := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- **The upper bound** for `n + 2` numbered classes. -/
theorem cols_upper {C : ℝ} (hC : ∀ (M : Model) (ι : Type) [Fintype ι] [DecidableEq ι] (E : Finset M.Cell)
    (U : ι → Finset M.Nam), Fintype.card ι = M.n → (∀ v, M.deg Eᶜ v ≤ 2) → 0 < numCompletions M.L E U →
      Real.log (numCompletions M.L E U) ≤ (M.n : ℝ) ^ 2 * (Real.log M.n - 3) + C * (M.n : ℝ) ^ (2 - 1 / 4 : ℝ))
    (hn : Fintype.card α = n) (z : Fin n) (pos : 0 < (cols L (Fin n ⊕ Fin 2)).card) :
    Real.log (cols L (Fin n ⊕ Fin 2)).card ≤
      8 * n * Real.log (n + 1) + ((n : ℝ) ^ 2 * (Real.log n - 3) + C * (n : ℝ) ^ (2 - 1 / 4 : ℝ)) := by
  let fib : KeyT α n → ℕ := fun t => ((cols L (Fin n ⊕ Fin 2)).filter fun f => key L f = t).card
  obtain ⟨f₀, hf₀⟩ := card_pos.1 pos
  obtain ⟨t, -, max⟩ := exists_max_image univ fib ⟨key L f₀, mem_univ _⟩
  have total : (cols L (Fin n ⊕ Fin 2)).card ≤ Fintype.card (KeyT α n) * fib t := by
    rw [card_eq_sum_card_fiberwise (f := key L) (t := univ) fun _ _ => mem_univ _, ← card_univ, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun t' _ => max t' (mem_univ _)
  have fpos : 0 < fib t := by
    by_contra q
    have : fib t = 0 := by omega
    rw [this, mul_zero] at total; omega
  obtain ⟨f, hf⟩ := card_pos.1 fpos
  obtain ⟨f1, f2⟩ := mem_filter.1 hf
  have le := fiber_le row col hn z t
  have npos : 0 < numCompletions L (EK t) (UK t) := fpos.trans_le le
  have b := hC (sq L row col) (Fin n) (EK t) (UK t) (by rw [Fintype.card_fin]; exact hn.symm)
    (fun v => by rw [← f2]; exact out_le row col f1 v) npos
  have hM : (sq L row col).n = n := hn
  rw [hM] at b
  have all : (cols L (Fin n ⊕ Fin 2)).card ≤ (n + 1) ^ (8 * n) * numCompletions L (EK t) (UK t) :=
    total.trans (Nat.mul_le_mul (card_keys hn) le)
  have all' : ((cols L (Fin n ⊕ Fin 2)).card : ℝ) ≤ ((n : ℝ) + 1) ^ (8 * n) * numCompletions L (EK t) (UK t) := by exact_mod_cast all
  have p1 : (0 : ℝ) < numCompletions L (EK t) (UK t) := by exact_mod_cast npos
  have l := Real.log_le_log (by exact_mod_cast pos) all'
  rw [Real.log_mul (by positivity) p1.ne', Real.log_pow] at l
  push_cast at l
  refine l.trans (add_le_add le_rfl b)

end Groups.PartialProof
