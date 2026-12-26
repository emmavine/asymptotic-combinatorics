module

public import Groups.Labels.Ops

/-!
# Lists of balanced operations, second part: the uses of the places

`op T x`, for `x : Al T`: all the operations. `use x s q`: the operation `x` uses the pair `q.2` in the row `q.1` with the
sign `s`. A place on the names which is used through a rectangle of `A` is in `G`; one which is used through a pair is not.
`sgP`: the sign which is available for the last rectangles.
-/

@[expose] public section

namespace Groups.Labels

open Finset

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι] {B : Base M ι} (T : Attach B)

/-- All the operations. -/
abbrev Al := B.Fo ⊕ {r // r ∈ T.E}

def op : Al T → Op M ι
  | .inl ω => opF T ω
  | .inr r => opE B r.1

def use : Al T → ℤ → ι × B.Pr → Prop
  | .inl ω => fun s q => puse T ω s q
  | .inr r => fun s q => (s = 1 ∧ r.1.Pos q) ∨ (s = -1 ∧ r.1.Neg q)

def Apos : Al T → ι × M.Nam → Prop
  | .inl ω => apos ω
  | .inr _ => fun _ => False

def Aneg : Al T → ι × M.Nam → Prop
  | .inl ω => aneg ω
  | .inr _ => fun _ => False

theorem op_pos (x : Al T) (i : ι) (v : M.Nam) : (op T x).Pos (i, v) ↔ Apos T x (i, v) ∨
    (∃ P, v = B.np P ∧ use T x 1 (i, P)) ∨ ∃ P, v = B.nm P ∧ use T x (-1) (i, P) := by
  rcases x with ω | r
  · exact opF_pos T ω i v
  · simp only [op, opE_pos, use, Apos, false_or, true_and, show ¬((1 : ℤ) = -1) by decide, show ¬((-1 : ℤ) = 1) by decide,
      false_and, or_false]

theorem op_neg (x : Al T) (i : ι) (v : M.Nam) : (op T x).Neg (i, v) ↔ Aneg T x (i, v) ∨
    (∃ P, v = B.np P ∧ use T x (-1) (i, P)) ∨ ∃ P, v = B.nm P ∧ use T x 1 (i, P) := by
  rcases x with ω | r
  · exact opF_neg T ω i v
  · simp only [op, opE_neg, use, Aneg, false_or, true_and, show ¬((1 : ℤ) = -1) by decide, show ¬((-1 : ℤ) = 1) by decide,
      false_and, or_false]

theorem mem_G_of_A {x : Al T} {p : ι × M.Nam} (h : Apos T x p ∨ Aneg T x p) : p ∈ T.G := by
  rcases x with (r | w) | r
  · exact T.A_G r.1 r.2 p h
  · exact (or_self_iff.1 h).elim
  · exact (or_self_iff.1 h).elim

theorem notMem_G_of_use {x : Al T} {s : ℤ} (s0 : s ≠ 0) {i : ι} {P : B.Pr} (h : use T x s (i, P)) :
    (i, B.np P) ∉ T.G ∧ (i, B.nm P) ∉ T.G := by
  rcases x with ω | r
  · obtain ⟨u, e, h⟩ := h
    have := T.g_out ⟨ω, u⟩ i (by rw [h]; exact s0)
    have e' : T.pr ⟨ω, u⟩ = P := e
    rw [← e']; exact this
  · exact T.E_out r.1 r.2 i P (h.imp (fun q => q.2) fun q => q.2)

/-! ## The available signs -/

/-- One unit at most uses a pair in a row. -/
theorem puse_unique {ω ω' : B.Fo} {s s' : ℤ} (s0 : s ≠ 0) (s0' : s' ≠ 0) {q : ι × B.Pr} (h : puse T ω s q)
    (h' : puse T ω' s' q) : ω = ω' ∧ s = s' := by
  obtain ⟨u, e, h⟩ := h
  obtain ⟨u', e', h'⟩ := h'
  have : (⟨ω, u⟩ : B.Occ) = ⟨ω', u'⟩ := by
    by_contra ne
    exact T.pr_ne ne (by rw [h]; exact s0) (by rw [h']; exact s0') (e.trans e'.symm)
  refine ⟨congrArg Sigma.fst this, ?_⟩
  rw [← h, ← h', this]

theorem pent_of_puse {ω : B.Fo} {s : ℤ} (s0 : s ≠ 0) {q : ι × B.Pr} (h : puse T ω s q) : pent T ω q = s := by
  obtain ⟨u, e, h⟩ := h
  unfold pent
  rw [sum_eq_single u, if_pos e, h]
  · intro u' _ ne
    split_ifs with e'
    · by_contra z
      exact T.pr_ne (o := ⟨ω, u'⟩) (o' := ⟨ω, u⟩) (fun h => ne (by simpa using h)) z (by rw [h]; exact s0) (e'.trans e.symm)
    · rfl
  · exact fun h => absurd (mem_univ u) h

theorem pent_ne_zero {ω : B.Fo} {q : ι × B.Pr} (h : pent T ω q ≠ 0) : ∃ s, (s = -1 ∨ s = 1) ∧ puse T ω s q := by
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at hu with e
  · refine ⟨B.sn ⟨ω, u⟩ q.1, ?_, u, e, rfl⟩
    rcases B.sn_cases ⟨ω, u⟩ q.1 with h | h | h
    exacts [Or.inl h, absurd h hu, Or.inr h]
  · exact absurd rfl hu

/-- The sign available for the last rectangles: the opposite of the unit which uses the place, `0` if there is none. -/
def sgP (q : ι × B.Pr) : ℤ := -∑ ω, pent T ω q

open scoped Classical in
theorem sum_pent_of_puse (Q : Finset B.Fo) {ω : B.Fo} {s : ℤ} (s0 : s ≠ 0) {q : ι × B.Pr} (h : puse T ω s q) :
    ∑ ω' ∈ Q, pent T ω' q = if ω ∈ Q then s else 0 := by
  have z : ∀ ω' ∈ Q, ω' ≠ ω → pent T ω' q = 0 := by
    intro ω' _ ne
    by_contra h'
    obtain ⟨s', hs, h'⟩ := pent_ne_zero T h'
    exact ne (puse_unique T (by rcases hs with rfl | rfl <;> decide) s0 h' h).1
  split_ifs with m
  · rw [sum_eq_single_of_mem ω m z, pent_of_puse T s0 h]
  · exact sum_eq_zero fun ω' hω' => z ω' hω' fun e => m (e ▸ hω')

theorem sgP_of_puse {ω : B.Fo} {s : ℤ} (s0 : s ≠ 0) {q : ι × B.Pr} (h : puse T ω s q) : sgP T q = -s := by
  unfold sgP
  rw [sum_pent_of_puse T univ s0 h, if_pos (mem_univ _)]

theorem sgP_cases (q : ι × B.Pr) : (∀ ω, pent T ω q = 0) ∨ ∃ ω s, (s = -1 ∨ s = 1) ∧ puse T ω s q := by
  by_cases h : ∀ ω, pent T ω q = 0
  · exact Or.inl h
  · obtain ⟨ω, h⟩ := not_forall.1 h
    obtain ⟨s, hs, h⟩ := pent_ne_zero T h
    exact Or.inr ⟨ω, s, hs, h⟩

theorem sgP_val (q : ι × B.Pr) : sgP T q = -1 ∨ sgP T q = 0 ∨ sgP T q = 1 := by
  rcases sgP_cases T q with h | ⟨ω, s, hs, h⟩
  · exact Or.inr (Or.inl (by unfold sgP; rw [sum_eq_zero fun ω _ => h ω, neg_zero]))
  · rw [sgP_of_puse T (by rcases hs with rfl | rfl <;> decide) h]
    rcases hs with rfl | rfl <;> decide

/-! ## Uniqueness of the uses -/

/-- The last rectangles respect the available signs. -/
def Esg : Prop := ∀ r ∈ T.E, ∀ q, (r.Pos q → sgP T q ≠ -1) ∧ (r.Neg q → sgP T q ≠ 1)

variable {T}

theorem use_unique (hs : Esg T) (Q : Finset (Al T)) {i : ι}
    (hEp : ∀ P, ∀ r r', .inr r ∈ Q → .inr r' ∈ Q → r.1.Pos (i, P) → r'.1.Pos (i, P) → r = r')
    (hEn : ∀ P, ∀ r r', .inr r ∈ Q → .inr r' ∈ Q → r.1.Neg (i, P) → r'.1.Neg (i, P) → r = r') {s : ℤ}
    (s1 : s = 1 ∨ s = -1) {x y : Al T} (hx : x ∈ Q) (hy : y ∈ Q) {P : B.Pr} (h : use T x s (i, P)) (h' : use T y s (i, P)) :
    x = y := by
  have s0 : s ≠ 0 := by rcases s1 with rfl | rfl <;> decide
  have mixed : ∀ ω r, use T (.inl ω) s (i, P) → use T (.inr r) s (i, P) → False := by
    intro ω r a b
    have e := sgP_of_puse T s0 a
    rcases b with ⟨z, b⟩ | ⟨z, b⟩
    · exact (hs r.1 r.2 _).1 b (by rw [e, z])
    · exact (hs r.1 r.2 _).2 b (by rw [e, z]; rfl)
  rcases x with ω | r <;> rcases y with ω' | r'
  · exact congrArg Sum.inl (puse_unique T s0 s0 h h').1
  · exact (mixed ω r' h h').elim
  · exact (mixed ω' r h' h).elim
  · rcases h with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases h' with ⟨e', h'⟩ | ⟨e', h'⟩
    · exact congrArg Sum.inr (hEp P r r' hx hy h h')
    · rw [e] at e'; exact absurd e' (by decide)
    · rw [e] at e'; exact absurd e' (by decide)
    · exact congrArg Sum.inr (hEn P r r' hx hy h h')

/-- In a row `i`, at most one operation of `Q` uses a place positively, if this is true for the rectangles of the two kinds. -/
theorem pos_unique (hs : Esg T) (Q : Finset (Al T)) {i : ι} {v : M.Nam}
    (hA : ∀ r r', .inl (.inl r) ∈ Q → .inl (.inl r') ∈ Q → r.1.Pos (i, v) → r'.1.Pos (i, v) → r = r')
    (hEp : ∀ P, ∀ r r', .inr r ∈ Q → .inr r' ∈ Q → r.1.Pos (i, P) → r'.1.Pos (i, P) → r = r')
    (hEn : ∀ P, ∀ r r', .inr r ∈ Q → .inr r' ∈ Q → r.1.Neg (i, P) → r'.1.Neg (i, P) → r = r') {x y : Al T} (hx : x ∈ Q)
    (hy : y ∈ Q) (h : (op T x).Pos (i, v)) (h' : (op T y).Pos (i, v)) : x = y := by
  rcases (op_pos T x i v).1 h with h | ⟨P, e, h⟩ | ⟨P, e, h⟩ <;> rcases (op_pos T y i v).1 h' with h' | ⟨P', e', h'⟩ | ⟨P', e', h'⟩
  · rcases x with (r | w) | r
    · rcases y with (r' | w') | r'
      · rw [hA r r' hx hy h h']
      · exact h'.elim
      · exact h'.elim
    · exact h.elim
    · exact h.elim
  · rw [e'] at h; exact absurd (mem_G_of_A T (Or.inl h)) (notMem_G_of_use T (by decide) h').1
  · rw [e'] at h; exact absurd (mem_G_of_A T (Or.inl h)) (notMem_G_of_use T (by decide) h').2
  · rw [e] at h'; exact absurd (mem_G_of_A T (Or.inl h')) (notMem_G_of_use T (by decide) h).1
  · rw [e, B.np_inj] at e'; subst e'
    exact use_unique hs Q hEp hEn (Or.inl rfl) hx hy h h'
  · exact absurd (e.symm.trans e') (B.np_ne_nm _ _)
  · rw [e] at h'; exact absurd (mem_G_of_A T (Or.inl h')) (notMem_G_of_use T (by decide) h).2
  · exact absurd (e'.symm.trans e) (B.np_ne_nm _ _)
  · rw [e, B.nm_inj] at e'; subst e'
    exact use_unique hs Q hEp hEn (Or.inr rfl) hx hy h h'

theorem neg_unique (hs : Esg T) (Q : Finset (Al T)) {i : ι} {v : M.Nam}
    (hA : ∀ r r', .inl (.inl r) ∈ Q → .inl (.inl r') ∈ Q → r.1.Neg (i, v) → r'.1.Neg (i, v) → r = r')
    (hEp : ∀ P, ∀ r r', .inr r ∈ Q → .inr r' ∈ Q → r.1.Pos (i, P) → r'.1.Pos (i, P) → r = r')
    (hEn : ∀ P, ∀ r r', .inr r ∈ Q → .inr r' ∈ Q → r.1.Neg (i, P) → r'.1.Neg (i, P) → r = r') {x y : Al T} (hx : x ∈ Q)
    (hy : y ∈ Q) (h : (op T x).Neg (i, v)) (h' : (op T y).Neg (i, v)) : x = y := by
  rcases (op_neg T x i v).1 h with h | ⟨P, e, h⟩ | ⟨P, e, h⟩ <;> rcases (op_neg T y i v).1 h' with h' | ⟨P', e', h'⟩ | ⟨P', e', h'⟩
  · rcases x with (r | w) | r
    · rcases y with (r' | w') | r'
      · rw [hA r r' hx hy h h']
      · exact h'.elim
      · exact h'.elim
    · exact h.elim
    · exact h.elim
  · rw [e'] at h; exact absurd (mem_G_of_A T (Or.inr h)) (notMem_G_of_use T (by decide) h').1
  · rw [e'] at h; exact absurd (mem_G_of_A T (Or.inr h)) (notMem_G_of_use T (by decide) h').2
  · rw [e] at h'; exact absurd (mem_G_of_A T (Or.inr h')) (notMem_G_of_use T (by decide) h).1
  · rw [e, B.np_inj] at e'; subst e'
    exact use_unique hs Q hEp hEn (Or.inr rfl) hx hy h h'
  · exact absurd (e.symm.trans e') (B.np_ne_nm _ _)
  · rw [e] at h'; exact absurd (mem_G_of_A T (Or.inr h')) (notMem_G_of_use T (by decide) h).2
  · exact absurd (e'.symm.trans e) (B.np_ne_nm _ _)
  · rw [e, B.nm_inj] at e'; subst e'
    exact use_unique hs Q hEp hEn (Or.inl rfl) hx hy h h'

/-! ## Signs, partners, multiplicities -/

/-- A place used by an operation: in the first table with the sign of a rectangle of `A`, or outside `G`. -/
theorem sign_of_pos {x : Al T} {p : ι × M.Nam} (h : (op T x).Pos p) : (∃ r ∈ B.A, r.Pos p) ∨ p ∉ T.G := by
  obtain ⟨i, v⟩ := p
  rcases (op_pos T x i v).1 h with h | ⟨P, e, h⟩ | ⟨P, e, h⟩
  · rcases x with (r | w) | r
    · exact Or.inl ⟨r.1, r.2, h⟩
    · exact h.elim
    · exact h.elim
  · rw [e]; exact Or.inr (notMem_G_of_use T (by decide) h).1
  · rw [e]; exact Or.inr (notMem_G_of_use T (by decide) h).2

theorem sign_of_neg {x : Al T} {p : ι × M.Nam} (h : (op T x).Neg p) : (∃ r ∈ B.A, r.Neg p) ∨ p ∉ T.G := by
  obtain ⟨i, v⟩ := p
  rcases (op_neg T x i v).1 h with h | ⟨P, e, h⟩ | ⟨P, e, h⟩
  · rcases x with (r | w) | r
    · exact Or.inl ⟨r.1, r.2, h⟩
    · exact h.elim
    · exact h.elim
  · rw [e]; exact Or.inr (notMem_G_of_use T (by decide) h).1
  · rw [e]; exact Or.inr (notMem_G_of_use T (by decide) h).2

theorem rows_A {r : {r // r ∈ B.A}} {i j : ι} (h : (op T (.inl (.inl r))).Rows i j) : r.1.Rows i j := by
  rcases h with h | h
  · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem rows_E {r : {r // r ∈ T.E}} {i j : ι} (h : (op T (.inr r)).Rows i j) : r.1.Rows i j := by
  rcases h with h | h
  · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **Unique partner.** -/
theorem partner (hs : Esg T) (hA : ∀ p j, (B.A.filter fun r => r.Pos p ∧ r.Rows p.1 j).card ≤ 1)
    (hE : ∀ q j, (T.E.filter fun r => r.Pos q ∧ r.Rows q.1 j).card ≤ 1 ∧ (T.E.filter fun r => r.Neg q ∧ r.Rows q.1 j).card ≤ 1)
    (p : ι × M.Nam) (j : ι) (x y : Al T) (hx : (op T x).Pos p ∧ (op T x).Rows p.1 j)
    (hy : (op T y).Pos p ∧ (op T y).Rows p.1 j) : x = y := by
  classical
  obtain ⟨i, v⟩ := p
  refine pos_unique hs (univ.filter fun z => (op T z).Rows i j) (i := i) (v := v) ?_ ?_ ?_ (mem_filter.2 ⟨mem_univ _, hx.2⟩)
    (mem_filter.2 ⟨mem_univ _, hy.2⟩) hx.1 hy.1
  · intro r r' h h' p p'
    exact Subtype.ext (card_le_one.1 (hA (i, v) j) _ (mem_filter.2 ⟨r.2, p, rows_A (mem_filter.1 h).2⟩) _
      (mem_filter.2 ⟨r'.2, p', rows_A (mem_filter.1 h').2⟩))
  · intro P r r' h h' p p'
    exact Subtype.ext (card_le_one.1 (hE (i, P) j).1 _ (mem_filter.2 ⟨r.2, p, rows_E (mem_filter.1 h).2⟩) _
      (mem_filter.2 ⟨r'.2, p', rows_E (mem_filter.1 h').2⟩))
  · intro P r r' h h' p p'
    exact Subtype.ext (card_le_one.1 (hE (i, P) j).2 _ (mem_filter.2 ⟨r.2, p, rows_E (mem_filter.1 h).2⟩) _
      (mem_filter.2 ⟨r'.2, p', rows_E (mem_filter.1 h').2⟩))

/-- **Multiplicity.** -/
theorem uses_le {a e : ℕ} (hA : ∀ p, uses B.A p ≤ a) (hE : ∀ q, uses T.E q ≤ e) (p : ι × M.Nam) :
    (univ.filter fun x => (op T x).Pos p ∨ (op T x).Neg p).card ≤ a + (1 + e) := by
  classical
  obtain ⟨i, v⟩ := p
  -- the pair which contains `v`, if there is one
  have pairs : ∀ {P Q : B.Pr}, (v = B.np P ∨ v = B.nm P) → (v = B.np Q ∨ v = B.nm Q) → P = Q := by
    rintro P Q (h | h) (h' | h')
    · exact B.np_inj.1 (h.symm.trans h')
    · exact absurd (h.symm.trans h') (B.np_ne_nm _ _)
    · exact absurd (h'.symm.trans h) (B.np_ne_nm _ _)
    · exact B.nm_inj.1 (h.symm.trans h')
  set XA : Finset (Al T) := (univ.filter fun r : {r // r ∈ B.A} => r.1.Pos (i, v) ∨ r.1.Neg (i, v)).image fun r => .inl (.inl r)
  set XF : Finset (Al T) := (univ.filter fun ω : B.Fo => ∃ P s, (v = B.np P ∨ v = B.nm P) ∧ s ≠ 0 ∧ puse T ω s (i, P)).image .inl
  set XE : Finset (Al T) := (univ.filter fun r : {r // r ∈ T.E} => ∃ P, (v = B.np P ∨ v = B.nm P) ∧
    (r.1.Pos (i, P) ∨ r.1.Neg (i, P))).image .inr
  have cover : (univ.filter fun x => (op T x).Pos (i, v) ∨ (op T x).Neg (i, v)) ⊆ XA ∪ (XF ∪ XE) := by
    intro x hx
    have split : (Apos T x (i, v) ∨ Aneg T x (i, v)) ∨ ∃ P s, (v = B.np P ∨ v = B.nm P) ∧ s ≠ 0 ∧ use T x s (i, P) := by
      rcases (mem_filter.1 hx).2 with h | h
      · rcases (op_pos T x i v).1 h with h | ⟨P, e, h⟩ | ⟨P, e, h⟩
        exacts [Or.inl (Or.inl h), Or.inr ⟨P, 1, Or.inl e, by decide, h⟩, Or.inr ⟨P, -1, Or.inr e, by decide, h⟩]
      · rcases (op_neg T x i v).1 h with h | ⟨P, e, h⟩ | ⟨P, e, h⟩
        exacts [Or.inl (Or.inr h), Or.inr ⟨P, -1, Or.inl e, by decide, h⟩, Or.inr ⟨P, 1, Or.inr e, by decide, h⟩]
    rcases split with h | ⟨P, s, e, s0, h⟩
    · rcases x with (r | w) | r
      · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, h⟩))
      · exact (or_self_iff.1 h).elim
      · exact (or_self_iff.1 h).elim
    · refine mem_union_right _ ?_
      rcases x with ω | r
      · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, P, s, e, s0, h⟩))
      · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, P, e, h.imp (fun q => q.2) fun q => q.2⟩))
  refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ((card_union_le _ _).trans
    (Nat.add_le_add ?_ ?_))))
  · refine card_image_le.trans (le_trans ?_ (hA (i, v)))
    exact card_le_card_of_injOn (fun r => r.1) (fun r hr => mem_coe.2 (mem_filter.2 ⟨r.2, (mem_filter.1 hr).2⟩))
      Subtype.val_injective.injOn
  · refine card_image_le.trans (card_le_one.2 fun ω hω ω' hω' => ?_)
    obtain ⟨P, s, e, s0, h⟩ := (mem_filter.1 hω).2
    obtain ⟨P', s', e', s0', h'⟩ := (mem_filter.1 hω').2
    rw [← pairs e e'] at h'
    exact (puse_unique T s0 s0' h h').1
  · refine card_image_le.trans ?_
    by_cases hv : ∃ P, v = B.np P ∨ v = B.nm P
    · obtain ⟨P, hP⟩ := hv
      refine le_trans ?_ (hE (i, P))
      refine card_le_card_of_injOn (fun r => r.1) (fun r hr => ?_) Subtype.val_injective.injOn
      obtain ⟨P', e, h⟩ := (mem_filter.1 (mem_coe.1 hr)).2
      rw [← pairs hP e] at h
      exact mem_coe.2 (mem_filter.2 ⟨r.2, h⟩)
    · rw [filter_false_of_mem fun r _ ⟨P, e, _⟩ => hv ⟨P, e⟩, card_empty]; exact Nat.zero_le _

end Groups.Labels
