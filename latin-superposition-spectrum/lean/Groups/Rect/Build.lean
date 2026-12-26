module

public import Groups.Rect.Choice

/-!
# The list without formal names

A rectangle `r` of `l`, with rows `a, b`, columns `s, t`, positive at `(a, s)`, `(b, t)`, becomes a circuit in which each formal place
`f = (a, s)` is replaced by the path `im a, y f, k f, im s`. In each row `i` of the circuit there is one positive column `x` and one
negative column `x'`: we take the rectangle `((i, x), (jj r, x'))`. As the column sums of the circuit are zero, the sum of these
rectangles is the circuit. The rows are numbered by `Tag`: the two rows of `r`, and one row `k f` for each corner `f`.
-/

@[expose] public section

namespace Groups.RectProof

open Finset

variable {J X F Y : Type} [Fintype J] [Fintype X] [Fintype F] [Fintype Y] [DecidableEq J] [DecidableEq X] [DecidableEq F]
  [DecidableEq Y] {sg : J × X → ℤ} {Φ : Finset (J × X)} {l : Finset (Rect (J ⊕ F) (X ⊕ Y))} {c A : ℕ}

section Corner

variable {R K : Type} [DecidableEq R] [DecidableEq K]

/-- The corner number `(β, γ)`; it is positive if `β = γ`. -/
def cor (r : Rect R K) (β γ : Bool) : R × K := (if β then r.1.1 else r.2.1, if γ then r.1.2 else r.2.2)

lemma cor_mem (r : Rect R K) (β γ : Bool) : cor r β γ ∈ corners r := by
  unfold corners cor
  cases β <;> cases γ <;> simp

lemma cor_inj {r : Rect R K} (h : r.Ok) {β γ β' γ' : Bool} (e : cor r β γ = cor r β' γ') : β = β' ∧ γ = γ' := by
  obtain ⟨h1, h2⟩ := h
  unfold cor at e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  constructor
  · cases β <;> cases β' <;> simp_all
  · cases γ <;> cases γ' <;> simp_all

/-- `r` uses the corner with the sign given by `σ` (`true`: positively). -/
def Sgn (r : Rect R K) (σ : Bool) (q : R × K) : Prop := if σ then r.Pos q else r.Neg q

lemma cor_sgn (r : Rect R K) (β γ : Bool) : Sgn r (β == γ) (cor r β γ) := by
  unfold Sgn cor Rect.Pos Rect.Neg
  cases β <;> cases γ <;> simp

lemma ent_eq (r : Rect R K) (q : R × K) : r.ent q =
    ∑ β : Bool, ∑ γ : Bool, (if β = γ then 1 else -1) * if q = cor r β γ then (1 : ℤ) else 0 := by
  obtain ⟨a, s⟩ := q
  have k : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P ∧ Q then (1 : ℤ) else 0) = (if P then 1 else 0) * if Q then 1 else 0 := by
    intro P Q _ _
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  unfold Rect.ent cor
  simp only [Fintype.sum_bool, Prod.mk.injEq, if_true, Bool.false_eq_true, if_false, reduceCtorEq, k]
  ring

end Corner

variable (D : Data sg Φ l c A)

namespace Data

/-- The first column of the path which replaces `q`. -/
def cc (q : (J ⊕ F) × (X ⊕ Y)) : X := if IsReal q then D.imC q.2 else D.y q

/-- The three places of the path of `q`; for a real place only the first one is used. -/
def P1 (q : (J ⊕ F) × (X ⊕ Y)) : J × X := (D.imR q.1, D.cc q)
def P2 (q : (J ⊕ F) × (X ⊕ Y)) : J × X := (D.k q, D.y q)
def P3 (q : (J ⊕ F) × (X ⊕ Y)) : J × X := (D.k q, D.imC q.2)

end Data

/-- The rows of the circuit. -/
abbrev Tag := Bool ⊕ (Bool × Bool)

/-- A row `k f` exists only for a formal corner `f`. -/
def Valid (r : Rect (J ⊕ F) (X ⊕ Y)) : Tag → Prop
  | .inl _ => True
  | .inr q => ¬IsReal (cor r q.1 q.2)

instance (r : Rect (J ⊕ F) (X ⊕ Y)) (τ : Tag) : Decidable (Valid r τ) := by
  cases τ <;> unfold Valid <;> infer_instance

namespace Data

/-- The row, the positive column and the negative column. -/
def ro (r : Rect (J ⊕ F) (X ⊕ Y)) : Tag → J
  | .inl β => D.imR (if β then r.1.1 else r.2.1)
  | .inr q => D.k (cor r q.1 q.2)

def po (r : Rect (J ⊕ F) (X ⊕ Y)) : Tag → X
  | .inl β => D.cc (cor r β β)
  | .inr q => if q.1 = q.2 then D.imC (cor r q.1 q.2).2 else D.y (cor r q.1 q.2)

def ne (r : Rect (J ⊕ F) (X ⊕ Y)) : Tag → X
  | .inl β => D.cc (cor r β !β)
  | .inr q => if q.1 = q.2 then D.y (cor r q.1 q.2) else D.imC (cor r q.1 q.2).2

/-- The rectangle of a row of the circuit. -/
def fin (r : Rect (J ⊕ F) (X ⊕ Y)) (τ : Tag) : Rect J X := ((D.ro r τ, D.po r τ), (D.jj r, D.ne r τ))

/-- The final list. -/
def list (S : Finset (Rect (J ⊕ F) (X ⊕ Y))) : Finset (Rect J X) :=
  S.biUnion fun r => (univ.filter (Valid r)).image (D.fin r)

lemma mem_list {S : Finset (Rect (J ⊕ F) (X ⊕ Y))} {ρ : Rect J X} :
    ρ ∈ D.list S ↔ ∃ r ∈ S, ∃ τ, Valid r τ ∧ D.fin r τ = ρ := by
  unfold list
  simp only [mem_biUnion, mem_image, mem_filter, mem_univ, true_and]

/-! ## The columns of a circuit -/

variable (h : Input sg Φ l c A)
include h

lemma FU_mem {r} (hr : r ∈ l) {β γ : Bool} (hn : ¬IsReal (cor r β γ)) : cor r β γ ∈ FU l :=
  mem_filter.2 ⟨mem_Used.2 ⟨r, hr, cor_mem r β γ⟩, hn⟩

omit h in
lemma cor_col (r : Rect (J ⊕ F) (X ⊕ Y)) (β γ : Bool) : (cor r β γ).2 = if γ then r.1.2 else r.2.2 := rfl

omit h in
lemma y_KK {r : Rect (J ⊕ F) (X ⊕ Y)} {β γ : Bool} (hn : ¬IsReal (cor r β γ)) : D.y (cor r β γ) ∈ KK D.imC D.y r :=
  mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨cor_mem r β γ, hn⟩))

omit h in
lemma im_KK (r : Rect (J ⊕ F) (X ⊕ Y)) (β γ : Bool) : D.imC (cor r β γ).2 ∈ KK D.imC D.y r := by
  refine mem_union_left _ ?_
  rw [cor_col]
  cases γ <;> simp

omit h in
lemma cc_KK (r : Rect (J ⊕ F) (X ⊕ Y)) (β γ : Bool) : D.cc (cor r β γ) ∈ KK D.imC D.y r := by
  unfold cc
  split_ifs with h
  exacts [D.im_KK r β γ, D.y_KK h]

omit h in
lemma po_KK {r : Rect (J ⊕ F) (X ⊕ Y)} {τ : Tag} (hv : Valid r τ) : D.po r τ ∈ KK D.imC D.y r := by
  rcases τ with β | ⟨β, γ⟩
  · exact D.cc_KK r β β
  · unfold po
    dsimp only
    split_ifs
    exacts [D.im_KK r β γ, D.y_KK hv]

omit h in
lemma ne_KK {r : Rect (J ⊕ F) (X ⊕ Y)} {τ : Tag} (hv : Valid r τ) : D.ne r τ ∈ KK D.imC D.y r := by
  rcases τ with β | ⟨β, γ⟩
  · exact D.cc_KK r β _
  · unfold ne
    dsimp only
    split_ifs
    exacts [D.y_KK hv, D.im_KK r β γ]

/-- `im s ≠ im t`. -/
lemma im_col_inj {r} (hr : r ∈ l) {β γ β' γ' : Bool} (e : D.imC (cor r β γ).2 = D.imC (cor r β' γ').2) : γ = γ' := by
  have hne := D.imC_ne r hr
  rw [cor_col, cor_col] at e
  cases γ <;> cases γ' <;> simp_all

lemma y_ne_im {r} (hr : r ∈ l) {β γ : Bool} (hn : ¬IsReal (cor r β γ)) (β' γ' : Bool) :
    D.y (cor r β γ) ≠ D.imC (cor r β' γ').2 := by
  have := D.y_col r hr _ (cor_mem r β γ) hn
  rw [cor_col r β' γ']
  cases γ'
  exacts [this.2, this.1]

lemma y_inj {r} (hr : r ∈ l) {β γ β' γ' : Bool} (hn : ¬IsReal (cor r β γ)) (hn' : ¬IsReal (cor r β' γ'))
    (e : D.y (cor r β γ) = D.y (cor r β' γ')) : β = β' ∧ γ = γ' := by
  by_contra hc
  refine D.y_rect r hr _ (cor_mem r β γ) _ (cor_mem r β' γ') hn hn' (fun e' => hc ?_) e
  exact cor_inj (h.ok r hr) e'

lemma cc_inj {r} (hr : r ∈ l) {β γ β' γ' : Bool} (hne : γ ≠ γ') : D.cc (cor r β γ) ≠ D.cc (cor r β' γ') := by
  unfold cc
  split_ifs with h1 h2 h2 <;> intro e
  · exact hne (D.im_col_inj h hr e)
  · exact D.y_ne_im h hr h2 _ _ e.symm
  · exact D.y_ne_im h hr h1 _ _ e
  · exact hne (D.y_inj h hr h1 h2 e).2

/-- A real corner and a corner `im s` of another formal one with the same column have opposite signs. -/
lemma cc_im {r} (hr : r ∈ l) {β γ β' γ' : Bool} (hn : ¬IsReal (cor r β' γ'))
    (e : D.cc (cor r β γ) = D.imC (cor r β' γ').2) : γ = γ' ∧ β ≠ β' := by
  unfold cc at e
  split_ifs at e with h1
  · have h2 := D.im_col_inj h hr e
    exact ⟨h2, fun h3 => hn (by rw [← h2, ← h3]; exact h1)⟩
  · exact absurd e (D.y_ne_im h hr h1 _ _)

lemma cc_y {r} (hr : r ∈ l) {β γ β' γ' : Bool} (hn : ¬IsReal (cor r β' γ'))
    (e : D.cc (cor r β γ) = D.y (cor r β' γ')) : β = β' ∧ γ = γ' := by
  unfold cc at e
  split_ifs at e with h1
  · exact absurd e.symm (D.y_ne_im h hr hn _ _)
  · exact D.y_inj h hr h1 hn e

/-- The positive columns of the rows of a circuit are different. -/
lemma po_inj {r} (hr : r ∈ l) {τ τ' : Tag} (hv : Valid r τ) (hv' : Valid r τ') (e : D.po r τ = D.po r τ') : τ = τ' := by
  rcases τ with β | ⟨β, γ⟩ <;> rcases τ' with β' | ⟨β', γ'⟩ <;> unfold po at e <;> dsimp only at e
  · by_contra hne
    exact D.cc_inj h hr (fun h => hne (congrArg _ h)) e
  · exfalso
    split_ifs at e with h1
    · have := D.cc_im h hr hv' e
      exact this.2 (this.1.trans h1.symm)
    · have := D.cc_y h hr hv' e
      exact h1 (this.1.symm.trans this.2)
  · exfalso
    split_ifs at e with h1
    · have := D.cc_im h hr hv e.symm
      exact this.2 (this.1.trans h1.symm)
    · have := D.cc_y h hr hv e.symm
      exact h1 (this.1.symm.trans this.2)
  · split_ifs at e with h1 h2 h2
    · have h3 : γ = γ' := D.im_col_inj h hr e
      exact congrArg Sum.inr (Prod.ext (h1.trans (h3.trans h2.symm)) h3)
    · exact absurd e.symm (D.y_ne_im h hr hv' _ _)
    · exact absurd e (D.y_ne_im h hr hv _ _)
    · obtain ⟨h3, h4⟩ := D.y_inj h hr hv hv' e
      exact congrArg Sum.inr (Prod.ext h3 h4)

/-- The negative columns of the rows of a circuit are different. -/
lemma ne_inj {r} (hr : r ∈ l) {τ τ' : Tag} (hv : Valid r τ) (hv' : Valid r τ') (e : D.ne r τ = D.ne r τ') : τ = τ' := by
  rcases τ with β | ⟨β, γ⟩ <;> rcases τ' with β' | ⟨β', γ'⟩ <;> unfold ne at e <;> dsimp only at e
  · by_contra hne
    exact D.cc_inj h hr (fun h => hne (congrArg _ (Bool.not_inj h))) e
  · exfalso
    split_ifs at e with h1
    · have := D.cc_y h hr hv' e
      have h2 := this.2
      rw [this.1, h1] at h2
      exact (Bool.not_ne_self γ') h2
    · have := D.cc_im h hr hv' e
      have h2 := this.1
      have h3 := this.2
      cases β <;> cases β' <;> cases γ' <;> simp_all
  · exfalso
    split_ifs at e with h1
    · have := D.cc_y h hr hv e.symm
      have h2 := this.2
      rw [this.1, h1] at h2
      exact (Bool.not_ne_self γ) h2
    · have := D.cc_im h hr hv e.symm
      have h2 := this.1
      have h3 := this.2
      cases β' <;> cases β <;> cases γ <;> simp_all
  · split_ifs at e with h1 h2 h2
    · obtain ⟨h3, h4⟩ := D.y_inj h hr hv hv' e
      exact congrArg Sum.inr (Prod.ext h3 h4)
    · exact absurd e (D.y_ne_im h hr hv _ _)
    · exact absurd e.symm (D.y_ne_im h hr hv' _ _)
    · have h3 : γ = γ' := D.im_col_inj h hr e
      have h4 : ∀ a b c d : Bool, ¬a = c → ¬b = d → c = d → a = b := by decide
      exact congrArg Sum.inr (Prod.ext (h4 _ _ _ _ h1 h2 h3) h3)

/-- The positive and the negative column of a row are different. -/
lemma po_ne {r} (hr : r ∈ l) {τ : Tag} (hv : Valid r τ) : D.po r τ ≠ D.ne r τ := by
  rcases τ with β | ⟨β, γ⟩
  · exact D.cc_inj h hr (Bool.not_ne_self β).symm
  · unfold po ne
    dsimp only
    split_ifs
    exacts [(D.y_ne_im h hr hv _ _).symm, D.y_ne_im h hr hv _ _]

/-! ## The main places

A use of a place `(ro, po)` or `(ro, ne)` comes from exactly one corner of `r` and one of the three places of its path. -/

omit h in
/-- The three kinds of places. -/
def PP (q : (J ⊕ F) × (X ⊕ Y)) : Fin 3 → J × X := ![D.P1 q, D.P2 q, D.P3 q]

/-- The places of the paths are different. -/
lemma PP_inj {q q' : (J ⊕ F) × (X ⊕ Y)} (hq : q ∈ Used l) (hq' : q' ∈ Used l) {ν ν' : Fin 3} (hν : ν = 0 ∨ ¬IsReal q)
    (hν' : ν' = 0 ∨ ¬IsReal q') (e : D.PP q ν = D.PP q' ν') : q = q' ∧ ν = ν' := by
  -- a real place in use has a sign, the other ones are free
  have real : ∀ q ∈ Used l, IsReal q → ∃ i x, q = (.inl i, .inl x) ∧ sg (i, x) ≠ 0 ∧ D.P1 q = (i, x) := by
    rintro ⟨a, s⟩ hq ⟨h1, h2⟩
    obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 h1
    obtain ⟨x, rfl⟩ := Sum.isLeft_iff.1 h2
    obtain ⟨r, hr, hc⟩ := mem_Used.1 hq
    refine ⟨i, x, rfl, ?_, ?_⟩
    · have := h.sign r hr i x
      rcases mem_corners.1 hc with h3 | h3
      · rw [this.1 h3]; norm_num
      · rw [this.2 h3]; norm_num
    · unfold P1 cc
      rw [if_pos ⟨h1, h2⟩, D.imR_inl, D.imC_inl]
  have free : ∀ q ∈ Used l, ¬IsReal q → ∀ ν, Free sg Φ (D.PP q ν) := by
    intro q hq hn ν
    have hf : q ∈ FU l := mem_filter.2 ⟨hq, hn⟩
    fin_cases ν
    · change Free sg Φ (D.P1 q)
      unfold P1 cc
      rw [if_neg hn]; exact D.y_free q hf
    · exact (D.k_free q hf).1
    · exact (D.k_free q hf).2
  by_cases h1 : IsReal q <;> by_cases h2 : IsReal q'
  · have e1 := hν.resolve_right (not_not.2 h1)
    have e2 := hν'.resolve_right (not_not.2 h2)
    subst e1; subst e2
    obtain ⟨i, x, rfl, -, e3⟩ := real q hq h1
    obtain ⟨i', x', rfl, -, e4⟩ := real q' hq' h2
    change D.P1 _ = D.P1 _ at e
    rw [e3, e4] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl⟩
  · exfalso
    have e1 := hν.resolve_right (not_not.2 h1)
    subst e1
    obtain ⟨i, x, -, e2, e3⟩ := real q hq h1
    have := (free q' hq' h2 ν').1
    rw [← e] at this
    change sg (D.P1 q) = 0 at this
    rw [e3] at this
    exact e2 this
  · exfalso
    have e1 := hν'.resolve_right (not_not.2 h2)
    subst e1
    obtain ⟨i, x, -, e2, e3⟩ := real q' hq' h2
    have := (free q hq h1 ν).1
    rw [e] at this
    change sg (D.P1 q') = 0 at this
    rw [e3] at this
    exact e2 this
  · have hf : q ∈ FU l := mem_filter.2 ⟨hq, h1⟩
    have hf' : q' ∈ FU l := mem_filter.2 ⟨hq', h2⟩
    have e1 : D.P1 q = (D.imR q.1, D.y q) := by unfold P1 cc; rw [if_neg h1]
    have e1' : D.P1 q' = (D.imR q'.1, D.y q') := by unfold P1 cc; rw [if_neg h2]
    have self : ∀ q ∈ FU l, D.y q ≠ D.imC q.2 := by
      intro q hq
      obtain ⟨h3, h4⟩ := mem_filter.1 hq
      obtain ⟨r, hr, hc⟩ := mem_Used.1 h3
      have := D.y_col r hr q hc h4
      rcases corner_col hc with h5 | h5 <;> rw [h5]
      exacts [this.1, this.2]
    by_cases hqq : q = q'
    · subst hqq
      refine ⟨rfl, ?_⟩
      have a1 : D.P1 q ≠ D.P2 q := fun e => (D.k_im q hf q hf (by
        rw [e1] at e; exact (congrArg Prod.fst e).symm)).1 rfl
      have a2 : D.P1 q ≠ D.P3 q := fun e => (D.k_im q hf q hf (by
        rw [e1] at e; exact (congrArg Prod.fst e).symm)).1 rfl
      have a3 : D.P2 q ≠ D.P3 q := fun e => self q hf (congrArg Prod.snd e)
      fin_cases ν <;> fin_cases ν' <;> first
        | rfl
        | exact absurd e a1
        | exact absurd e a2
        | exact absurd e a3
        | exact absurd e.symm a1
        | exact absurd e.symm a2
        | exact absurd e.symm a3
    · exfalso
      fin_cases ν <;> fin_cases ν'
      · change D.P1 q = D.P1 q' at e
        rw [e1, e1'] at e
        obtain ⟨e2, e3⟩ := Prod.mk.inj e
        exact D.y_row q hf q' hf' hqq e2 e3
      · change D.P1 q = D.P2 q' at e
        rw [e1] at e
        obtain ⟨e2, e3⟩ := Prod.mk.inj e
        exact (D.k_im q' hf' q hf e2.symm).1 e3.symm
      · change D.P1 q = D.P3 q' at e
        rw [e1] at e
        obtain ⟨e2, e3⟩ := Prod.mk.inj e
        exact (D.k_im q' hf' q hf e2.symm).2 e3.symm
      · change D.P2 q = D.P1 q' at e
        rw [e1'] at e
        obtain ⟨e2, e3⟩ := Prod.mk.inj e
        exact (D.k_im q hf q' hf' e2).1 e3
      · obtain ⟨e2, e3⟩ := Prod.mk.inj (show D.P2 q = D.P2 q' from e)
        exact (D.k_ne q hf q' hf' hqq e2).1 e3
      · obtain ⟨e2, e3⟩ := Prod.mk.inj (show D.P2 q = D.P3 q' from e)
        exact (D.k_ne q hf q' hf' hqq e2).2.1 e3
      · change D.P3 q = D.P1 q' at e
        rw [e1'] at e
        obtain ⟨e2, e3⟩ := Prod.mk.inj e
        exact (D.k_im q hf q' hf' e2).2 e3
      · obtain ⟨e2, e3⟩ := Prod.mk.inj (show D.P3 q = D.P2 q' from e)
        exact (D.k_ne q hf q' hf' hqq e2).2.2.1 e3
      · obtain ⟨e2, e3⟩ := Prod.mk.inj (show D.P3 q = D.P3 q' from e)
        exact (D.k_ne q hf q' hf' hqq e2).2.2.2 e3

end Data

end Groups.RectProof
