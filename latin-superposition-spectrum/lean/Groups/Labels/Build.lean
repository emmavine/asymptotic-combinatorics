module

public import Groups.Labels.Gen
public import Groups.Labels.Blocks
public import Groups.Labels.Choice

/-!
# Lists of balanced operations, fourth part: the construction, with explicit finite bounds
-/

@[expose] public section

namespace Groups.Labels

open Finset

variable {M : Model} {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The pairs of the occurrences -/

section Pairs

variable (B : Base M ι) (G : Finset (ι × M.Nam))

/-- The occurrences which touch the row `i`. -/
def touch (i : ι) : Finset B.Occ := univ.filter fun o => B.sn o i ≠ 0

theorem card_np_le {i : ι} {gr : ℕ} (h : (univ.filter fun v => (i, v) ∈ G).card ≤ gr) (s : B.S) :
    (univ.filter fun m => (i, B.np (s, m)) ∈ G ∨ (i, B.nm (s, m)) ∈ G).card ≤ 2 * gr := by
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  have a : (univ.filter fun m => (i, B.np (s, m)) ∈ G).card ≤ gr := by
    refine le_trans (card_le_card_of_injOn (fun m => B.np (s, m)) (fun m hm => ?_) fun m _ m' _ e => ?_) h
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hm)).2⟩)
    · exact congrArg Prod.snd (B.np_inj.1 e)
  have b : (univ.filter fun m => (i, B.nm (s, m)) ∈ G).card ≤ gr := by
    refine le_trans (card_le_card_of_injOn (fun m => B.nm (s, m)) (fun m hm => ?_) fun m _ m' _ e => ?_) h
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hm)).2⟩)
    · exact congrArg Prod.snd (B.nm_inj.1 e)
  omega

theorem exists_g {L₁ gr cap : ℕ} (hL : ∀ i, (touch B i).card ≤ L₁) (hG : ∀ i, (univ.filter fun v => (i, v) ∈ G).card ≤ gr)
    (h : Fintype.card ι * L₁ + cap * (4 * gr + 2 * L₁) < cap * B.N) :
    ∃ g : B.Occ → Fin B.N, (∀ o o' : B.Occ, o ≠ o' → (∃ i, B.sn o i ≠ 0 ∧ B.sn o' i ≠ 0) → g o ≠ g o') ∧
      (∀ o i, B.sn o i ≠ 0 → (i, B.np (o.2.1, g o)) ∉ G ∧ (i, B.nm (o.2.1, g o)) ∉ G) ∧
      ∀ P : B.Pr, (univ.filter fun o : B.Occ => (o.2.1, g o) = P).card ≤ cap := by
  classical
  have key := assign (N := B.N) (fun o : B.Occ => o.2.1)
    (fun o => univ.filter fun m => ∃ i, B.sn o i ≠ 0 ∧ ((i, B.np (o.2.1, m)) ∈ G ∨ (i, B.nm (o.2.1, m)) ∈ G))
    (fun o o' => o ≠ o' ∧ ∃ i, B.sn o i ≠ 0 ∧ B.sn o' i ≠ 0)
    (fun o o' ⟨ne, i, a, b⟩ => ⟨ne.symm, i, b, a⟩) (fun o ⟨ne, _⟩ => ne rfl) (a := 2 * L₁) (b := 4 * gr) (cap := cap)
    (tot := Fintype.card ι * L₁) (hb := ?hb) (ha := ?ha) (ht := ?ht)
    (by rwa [add_comm (2 * L₁)])
  · obtain ⟨g, h1, h2, h3⟩ := key
    refine ⟨g, fun o o' ne e => h2 o o' ⟨ne, e⟩, fun o i hi => ?_, fun P => ?_⟩
    · have := h1 o
      rw [mem_filter, not_and] at this
      exact not_or.1 fun e => this (mem_univ _) ⟨i, hi, e⟩
    · refine le_trans (card_le_card fun o ho => ?_) (h3 P.1 P.2)
      have e := (mem_filter.1 ho).2
      exact mem_filter.2 ⟨mem_univ _, congrArg Prod.fst e, congrArg Prod.snd e⟩
  · intro o
    have sub : (univ.filter fun m => ∃ i, B.sn o i ≠ 0 ∧ ((i, B.np (o.2.1, m)) ∈ G ∨ (i, B.nm (o.2.1, m)) ∈ G)) ⊆
        (univ.filter fun m => (B.r1 o.1, B.np (o.2.1, m)) ∈ G ∨ (B.r1 o.1, B.nm (o.2.1, m)) ∈ G) ∪
          univ.filter fun m => (B.r2 o.1, B.np (o.2.1, m)) ∈ G ∨ (B.r2 o.1, B.nm (o.2.1, m)) ∈ G := by
      intro m hm
      obtain ⟨i, hi, e⟩ := (mem_filter.1 hm).2
      rcases B.sn_ne_zero.1 hi with rfl | rfl
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, e⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, e⟩)
    have a := card_np_le B G (hG (B.r1 o.1)) o.2.1
    have b := card_np_le B G (hG (B.r2 o.1)) o.2.1
    have c := (card_le_card sub).trans (card_union_le _ _)
    omega
  · intro o
    have sub : (univ.filter fun o' => o ≠ o' ∧ ∃ i, B.sn o i ≠ 0 ∧ B.sn o' i ≠ 0) ⊆ touch B (B.r1 o.1) ∪ touch B (B.r2 o.1) := by
      intro o' ho'
      obtain ⟨-, i, hi, e⟩ := (mem_filter.1 ho').2
      rcases B.sn_ne_zero.1 hi with rfl | rfl
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, e⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, e⟩)
    have a := hL (B.r1 o.1)
    have b := hL (B.r2 o.1)
    have c := (card_le_card sub).trans (card_union_le _ _)
    omega
  · intro s
    have sub : (univ.filter fun o : B.Occ => o.2.1 = s) ⊆ univ.biUnion fun i => touch B i := fun o _ =>
      mem_biUnion.2 ⟨B.r1 o.1, mem_univ _, mem_filter.2 ⟨mem_univ _, B.sn_ne_zero.2 (Or.inl rfl)⟩⟩
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    rw [← card_univ, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => hL i

end Pairs

/-! ## The last rectangles -/

section Last

variable {B : Base M ι} (T : Attach B)

/-- The places of the pairs which must not be used by the last rectangles. -/
def forb : Finset (ι × B.Pr) := univ.filter fun q => (q.1, B.np q.2) ∈ T.G ∨ (q.1, B.nm q.2) ∈ T.G

theorem sgP_forb {q : ι × B.Pr} (h : q ∈ forb T) : sgP T q = 0 := by
  rcases sgP_cases T q with z | ⟨ω, s, hs, u⟩
  · unfold sgP; rw [sum_eq_zero fun ω _ => z ω, neg_zero]
  · have := notMem_G_of_use T (x := .inl ω) (by rcases hs with rfl | rfl <;> decide) u
    rcases (mem_filter.1 h).2 with h | h
    exacts [absurd h this.1, absurd h this.2]

theorem occ_of_sgP {q : ι × B.Pr} (h : sgP T q ≠ 0) : ∃ o : B.Occ, T.pr o = q.2 ∧ B.sn o q.1 ≠ 0 := by
  rcases sgP_cases T q with z | ⟨ω, s, hs, u, e, e'⟩
  · exact absurd (by unfold sgP; rw [sum_eq_zero fun ω _ => z ω, neg_zero]) h
  · exact ⟨⟨ω, u⟩, e, by rw [e']; rcases hs with rfl | rfl <;> decide⟩

theorem row_occ {L₁ : ℕ} (hL : ∀ i, (touch B i).card ≤ L₁) (i : ι) :
    (univ.filter fun P : B.Pr => ∃ o, T.pr o = P ∧ B.sn o i ≠ 0).card ≤ L₁ := by
  classical
  refine le_trans (card_le_card fun P hP => ?_) (card_image_le.trans (hL i) : ((touch B i).image T.pr).card ≤ L₁)
  obtain ⟨o, e, h⟩ := (mem_filter.1 hP).2
  exact mem_image.2 ⟨o, mem_filter.2 ⟨mem_univ _, h⟩, e⟩

theorem col_occ {cap : ℕ} (hc : ∀ P : B.Pr, (univ.filter fun o => T.pr o = P).card ≤ cap) (P : B.Pr) :
    (univ.filter fun i => ∃ o, T.pr o = P ∧ B.sn o i ≠ 0).card ≤ 2 * cap := by
  classical
  have sub : (univ.filter fun i => ∃ o, T.pr o = P ∧ B.sn o i ≠ 0) ⊆
      ((univ.filter fun o => T.pr o = P).image fun o => B.r1 o.1) ∪ (univ.filter fun o => T.pr o = P).image fun o => B.r2 o.1 := by
    intro i hi
    obtain ⟨o, e, h⟩ := (mem_filter.1 hi).2
    rcases B.sn_ne_zero.1 h with rfl | rfl
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, e⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, e⟩))
  have a := (card_image_le (s := univ.filter fun o => T.pr o = P) (f := fun o => B.r1 o.1)).trans (hc P)
  have b := (card_image_le (s := univ.filter fun o => T.pr o = P) (f := fun o => B.r2 o.1)).trans (hc P)
  have c := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- The same data, with the list `l` of last rectangles. -/
def withE (l : Finset (Rect ι B.Pr)) {C m : ℝ} (h : BlockList (sgP T) (forb T) C m l) : Attach B :=
  { T with
    E := l
    E_ok := h.ok
    E_dig := h.same
    E_out := fun r hr i P u => by
      have : (i, P) ∉ forb T := u.elim (fun p => ((h.sign r hr _).1 p).2) fun p => ((h.sign r hr _).2 p).2
      rw [forb, mem_filter, not_and] at this
      exact not_or.1 (this (mem_univ _)) }

theorem withE_sgP (l : Finset (Rect ι B.Pr)) {C m : ℝ} (h : BlockList (sgP T) (forb T) C m l) : sgP (withE T l h) = sgP T := rfl

theorem withE_sg (l : Finset (Rect ι B.Pr)) {C m : ℝ} (h : BlockList (sgP T) (forb T) C m l) : Esg (withE T l h) :=
  fun r hr q => ⟨fun p => ((h.sign r hr q).1 p).1, fun p => ((h.sign r hr q).2 p).1⟩

end Last

/-! ## The final list -/

section Final

variable {B : Base M ι} (T : Attach B) {sg : ι × M.Nam → ℤ} {Φ : Finset (ι × M.Nam)} {C₁ m₁ C₂ m₂ : ℝ}

theorem used_iff (x : Al T) (i : ι) (v : M.Nam) : (op T x).Pos (i, v) ∨ (op T x).Neg (i, v) →
    0 < uses B.A (i, v) ∨ ∃ P, (v = B.np P ∨ v = B.nm P) ∧ ((∃ o, T.pr o = P ∧ B.sn o i ≠ 0) ∨ 0 < uses T.E (i, P)) := by
  have pair : ∀ {P : B.Pr} {s : ℤ}, s ≠ 0 → use T x s (i, P) → (∃ o, T.pr o = P ∧ B.sn o i ≠ 0) ∨ 0 < uses T.E (i, P) := by
    intro P s s0 h
    rcases x with ω | r
    · obtain ⟨u, e, h⟩ := h
      exact Or.inl ⟨⟨ω, u⟩, e, by rw [h]; exact s0⟩
    · exact Or.inr (card_pos.2 ⟨r.1, mem_filter.2 ⟨r.2, h.imp (fun q => q.2) fun q => q.2⟩⟩)
  have rect : Apos T x (i, v) ∨ Aneg T x (i, v) → 0 < uses B.A (i, v) := by
    intro h
    rcases x with (r | w) | r
    · exact card_pos.2 ⟨r.1, mem_filter.2 ⟨r.2, h⟩⟩
    · exact (or_self_iff.1 h).elim
    · exact (or_self_iff.1 h).elim
  rintro (h | h)
  · rcases (op_pos T x i v).1 h with h | ⟨P, e, h⟩ | ⟨P, e, h⟩
    exacts [Or.inl (rect (Or.inl h)), Or.inr ⟨P, Or.inl e, pair (by decide) h⟩, Or.inr ⟨P, Or.inr e, pair (by decide) h⟩]
  · rcases (op_neg T x i v).1 h with h | ⟨P, e, h⟩ | ⟨P, e, h⟩
    exacts [Or.inl (rect (Or.inr h)), Or.inr ⟨P, Or.inl e, pair (by decide) h⟩, Or.inr ⟨P, Or.inr e, pair (by decide) h⟩]

/-- The numbers of used places in a row. -/
theorem row_used (hA : ∀ i k, ((univ.filter fun x => 0 < uses B.A (i, (k, x))).card : ℝ) ≤ m₁)
    (hE : ∀ i s, ((univ.filter fun m => 0 < uses T.E (i, (s, m))).card : ℝ) ≤ m₂) {L₁ : ℕ}
    (hL : ∀ i, (touch B i).card ≤ L₁) (i : ι) :
    ((univ.filter fun v => ∃ o ∈ lst T, o.Pos (i, v) ∨ o.Neg (i, v)).card : ℝ) ≤
      3 * m₁ + 2 * (L₁ + Fintype.card B.S * m₂) := by
  classical
  set PP : Finset B.Pr := (univ.filter fun P : B.Pr => ∃ o, T.pr o = P ∧ B.sn o i ≠ 0) ∪ univ.filter fun P => 0 < uses T.E (i, P)
  set XA : Finset M.Nam := univ.filter fun v => 0 < uses B.A (i, v)
  have sub : (univ.filter fun v => ∃ o ∈ lst T, o.Pos (i, v) ∨ o.Neg (i, v)) ⊆ XA ∪ (PP.image B.np ∪ PP.image B.nm) := by
    intro v hv
    obtain ⟨o, ho, h⟩ := (mem_filter.1 hv).2
    obtain ⟨x, -, rfl⟩ := mem_image.1 ho
    rcases used_iff T x i v h with h | ⟨P, e, h⟩
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · have hP : P ∈ PP := h.elim (fun h => mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩))
        fun h => mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
      rcases e with rfl | rfl
      · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hP))
      · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hP))
  have block : ∀ {K X : Type} [Fintype K] [Fintype X] [DecidableEq K] [DecidableEq X] (p : K × X → Prop) [DecidablePred p] {m : ℝ},
      (∀ k, ((univ.filter fun x => p (k, x)).card : ℝ) ≤ m) → ((univ.filter p).card : ℝ) ≤ Fintype.card K * m := by
    intro K X _ _ _ _ p _ m h
    have e : (univ.filter p).card = ∑ k, (univ.filter fun x => p (k, x)).card := by
      simp only [card_filter]
      rw [Fintype.sum_prod_type]
    rw [e, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun k _ => h k
  have a1 : (XA.card : ℝ) ≤ 3 * m₁ := by
    have := block (fun v : M.Nam => 0 < uses B.A (i, v)) (hA i)
    simpa using this
  have a2 : (PP.card : ℝ) ≤ L₁ + Fintype.card B.S * m₂ := by
    have h1 : ((univ.filter fun P : B.Pr => ∃ o, T.pr o = P ∧ B.sn o i ≠ 0).card : ℝ) ≤ L₁ := by exact_mod_cast row_occ T hL i
    have h2 := block (fun P : B.Pr => 0 < uses T.E (i, P)) (hE i)
    have h3 : PP.card ≤ (univ.filter fun P : B.Pr => ∃ o, T.pr o = P ∧ B.sn o i ≠ 0).card +
        (univ.filter fun P => 0 < uses T.E (i, P)).card := card_union_le _ _
    have h3 : (PP.card : ℝ) ≤ (univ.filter fun P : B.Pr => ∃ o, T.pr o = P ∧ B.sn o i ≠ 0).card +
        (univ.filter fun P => 0 < uses T.E (i, P)).card := by exact_mod_cast h3
    linarith
  have c : ((univ.filter fun v => ∃ o ∈ lst T, o.Pos (i, v) ∨ o.Neg (i, v)).card : ℝ) ≤ XA.card + (PP.card + PP.card) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le)) _))
  linarith

/-- The number of used places in a column. -/
theorem col_used (hA : ∀ v, ((univ.filter fun i => 0 < uses B.A (i, v)).card : ℝ) ≤ m₁)
    (hE : ∀ P, ((univ.filter fun i => 0 < uses T.E (i, P)).card : ℝ) ≤ m₂) (h2 : 0 ≤ m₂) {cap : ℕ}
    (hc : ∀ P : B.Pr, (univ.filter fun o => T.pr o = P).card ≤ cap) (v : M.Nam) :
    ((univ.filter fun i => ∃ o ∈ lst T, o.Pos (i, v) ∨ o.Neg (i, v)).card : ℝ) ≤ m₁ + (2 * cap + m₂) := by
  classical
  have key : ∀ i, (∃ o ∈ lst T, o.Pos (i, v) ∨ o.Neg (i, v)) → 0 < uses B.A (i, v) ∨
      ∃ P, (v = B.np P ∨ v = B.nm P) ∧ ((∃ o, T.pr o = P ∧ B.sn o i ≠ 0) ∨ 0 < uses T.E (i, P)) := by
    rintro i ⟨o, ho, h⟩
    obtain ⟨x, -, rfl⟩ := mem_image.1 ho
    exact used_iff T x i v h
  by_cases hv : ∃ P, v = B.np P ∨ v = B.nm P
  · obtain ⟨P, hP⟩ := hv
    have same : ∀ Q, (v = B.np Q ∨ v = B.nm Q) → Q = P := by
      rintro Q (h | h) <;> rcases hP with h' | h'
      · exact B.np_inj.1 (h.symm.trans h')
      · exact absurd (h.symm.trans h') (B.np_ne_nm _ _)
      · exact absurd (h'.symm.trans h) (B.np_ne_nm _ _)
      · exact B.nm_inj.1 (h.symm.trans h')
    have sub : (univ.filter fun i => ∃ o ∈ lst T, o.Pos (i, v) ∨ o.Neg (i, v)) ⊆ (univ.filter fun i => 0 < uses B.A (i, v)) ∪
        ((univ.filter fun i => ∃ o, T.pr o = P ∧ B.sn o i ≠ 0) ∪ univ.filter fun i => 0 < uses T.E (i, P)) := by
      intro i hi
      rcases key i (mem_filter.1 hi).2 with h | ⟨Q, e, h⟩
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · rw [same Q e] at h
        exact mem_union_right _ (h.elim (fun h => mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩))
          fun h => mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
    have c := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    have c := (Nat.cast_le (α := ℝ)).2 c
    push_cast at c
    have a : ((univ.filter fun i => ∃ o, T.pr o = P ∧ B.sn o i ≠ 0).card : ℝ) ≤ 2 * cap := by exact_mod_cast col_occ T hc P
    linarith [hA v, hE P]
  · have sub : (univ.filter fun i => ∃ o ∈ lst T, o.Pos (i, v) ∨ o.Neg (i, v)) ⊆ univ.filter fun i => 0 < uses B.A (i, v) := by
      intro i hi
      rcases key i (mem_filter.1 hi).2 with h | ⟨Q, e, h⟩
      · exact mem_filter.2 ⟨mem_univ _, h⟩
      · exact absurd ⟨Q, e⟩ hv
    have c := (Nat.cast_le (α := ℝ)).2 (card_le_card sub)
    have : (0 : ℝ) ≤ cap := Nat.cast_nonneg _
    linarith [hA v]

theorem mult_lst {a e : ℕ} (hA : ∀ p, uses B.A p ≤ a) (hE : ∀ q, uses T.E q ≤ e) (p : ι × M.Nam) :
    ((lst T).filter fun o => o.Pos p ∨ o.Neg p).card ≤ a + (1 + e) := by
  refine le_trans ?_ (uses_le hA hE p)
  unfold lst
  rw [filter_image]
  exact card_image_le

theorem partner_lst (hs : Esg T) (hA : ∀ p j, (B.A.filter fun r => r.Pos p ∧ r.Rows p.1 j).card ≤ 1)
    (hE : ∀ q j, (T.E.filter fun r => r.Pos q ∧ r.Rows q.1 j).card ≤ 1 ∧ (T.E.filter fun r => r.Neg q ∧ r.Rows q.1 j).card ≤ 1)
    (p : ι × M.Nam) (j : ι) : ((lst T).filter fun o => o.Pos p ∧ o.Rows p.1 j).card ≤ 1 := by
  refine card_le_one.2 fun o ho o' ho' => ?_
  obtain ⟨ho, h⟩ := mem_filter.1 ho
  obtain ⟨ho', h'⟩ := mem_filter.1 ho'
  obtain ⟨x, -, rfl⟩ := mem_image.1 ho
  obtain ⟨y, -, rfl⟩ := mem_image.1 ho'
  rw [partner hs hA hE p j x y h h']

end Final

end Groups.Labels
