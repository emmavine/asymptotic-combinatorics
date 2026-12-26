module

public import Groups.Rect.Build

/-!
# The properties of the final list
-/

@[expose] public section

namespace Groups.RectProof

open Finset

variable {J X F Y : Type} [Fintype J] [Fintype X] [Fintype F] [Fintype Y] [DecidableEq J] [DecidableEq X] [DecidableEq F]
  [DecidableEq Y] {sg : J × X → ℤ} {Φ : Finset (J × X)} {l : Finset (Rect (J ⊕ F) (X ⊕ Y))} {c A : ℕ}

instance {R K : Type} [DecidableEq R] [DecidableEq K] (r : Rect R K) (σ : Bool) (q : R × K) : Decidable (Sgn r σ q) := by
  unfold Sgn; infer_instance

lemma sgn_corners {R K : Type} [DecidableEq R] [DecidableEq K] {r : Rect R K} {σ : Bool} {q : R × K} (h : Sgn r σ q) :
    q ∈ corners r := by
  unfold Sgn at h
  split_ifs at h
  exacts [mem_corners.2 (Or.inl h), mem_corners.2 (Or.inr h)]

/-- The corner of the use with the sign `σ` in the row `τ`. -/
def mcor (σ : Bool) : Tag → Bool × Bool
  | .inl β => (β, if σ then β else !β)
  | .inr q => q

/-- The kind of this place. -/
def mnu (σ : Bool) : Tag → Fin 3
  | .inl _ => 0
  | .inr q => if (q.1 == q.2) = σ then 2 else 1

/-- The sign of the corner. -/
def msg (σ : Bool) (ν : Fin 3) : Bool := if ν = 1 then !σ else σ

lemma mcor_sign (σ : Bool) (τ : Tag) : ((mcor σ τ).1 == (mcor σ τ).2) = msg σ (mnu σ τ) := by
  revert σ τ; decide

lemma tag_eq : ∀ (σ : Bool) (τ τ' : Tag), mcor σ τ = mcor σ τ' → mnu σ τ = mnu σ τ' → τ = τ' := by
  decide

/-- The indicator of `a = b`. -/
def ind {T : Type} [DecidableEq T] (a b : T) : ℤ := if a = b then 1 else 0

lemma ind_pair {R K : Type} [DecidableEq R] [DecidableEq K] (p : R × K) (a : R) (b : K) :
    (if p = (a, b) then (1 : ℤ) else 0) = ind p.1 a * ind p.2 b := by
  obtain ⟨i, x⟩ := p
  unfold ind
  by_cases h1 : i = a <;> by_cases h2 : x = b <;> simp [h1, h2]

namespace Data

variable (D : Data sg Φ l c A)

/-- The column of the use with the sign `σ`. -/
def co (σ : Bool) (r : Rect (J ⊕ F) (X ⊕ Y)) (τ : Tag) : X := if σ then D.po r τ else D.ne r τ

/-- The corner of `r` of this use. -/
def mc (σ : Bool) (r : Rect (J ⊕ F) (X ⊕ Y)) (τ : Tag) : (J ⊕ F) × (X ⊕ Y) := cor r (mcor σ τ).1 (mcor σ τ).2

lemma main_place (σ : Bool) (r : Rect (J ⊕ F) (X ⊕ Y)) (τ : Tag) :
    (D.ro r τ, D.co σ r τ) = D.PP (mc σ r τ) (mnu σ τ) := by
  rcases τ with β | ⟨β, γ⟩
  · cases σ <;> rfl
  · cases σ <;> cases β <;> cases γ <;> rfl

lemma main_valid (σ : Bool) {r : Rect (J ⊕ F) (X ⊕ Y)} {τ : Tag} (hv : Valid r τ) :
    mnu σ τ = 0 ∨ ¬IsReal (mc σ r τ) := by
  rcases τ with β | ⟨β, γ⟩
  exacts [Or.inl rfl, Or.inr hv]

lemma main_sgn (σ : Bool) (r : Rect (J ⊕ F) (X ⊕ Y)) (τ : Tag) : Sgn r (msg σ (mnu σ τ)) (mc σ r τ) := by
  rw [← mcor_sign]
  exact cor_sgn r _ _

lemma co_KK (σ : Bool) {r : Rect (J ⊕ F) (X ⊕ Y)} {τ : Tag} (hv : Valid r τ) : D.co σ r τ ∈ KK D.imC D.y r := by
  unfold co
  split_ifs
  exacts [D.po_KK hv, D.ne_KK hv]

lemma sgn_fin (σ : Bool) (r : Rect (J ⊕ F) (X ⊕ Y)) (τ : Tag) (p : J × X) :
    Sgn (D.fin r τ) σ p ↔ p = (D.ro r τ, D.co σ r τ) ∨ p = (D.jj r, D.co (!σ) r τ) := by
  cases σ <;> rfl

variable (h : Input sg Φ l c A)
include h

lemma mc_used (σ : Bool) {r} (hr : r ∈ l) (τ : Tag) : mc σ r τ ∈ Used l := mem_Used.2 ⟨r, hr, cor_mem r _ _⟩

lemma co_inj (σ : Bool) {r} (hr : r ∈ l) {τ τ' : Tag} (hv : Valid r τ) (hv' : Valid r τ') (e : D.co σ r τ = D.co σ r τ') :
    τ = τ' := by
  unfold co at e
  split_ifs at e
  exacts [D.po_inj h hr hv hv' e, D.ne_inj h hr hv hv' e]

/-- Two equal main places with the same sign. -/
lemma main_main (σ : Bool) {r r'} (hr : r ∈ l) (hr' : r' ∈ l) {τ τ' : Tag} (hv : Valid r τ) (hv' : Valid r' τ')
    (e : (D.ro r τ, D.co σ r τ) = (D.ro r' τ', D.co σ r' τ')) :
    (∃ s, Sgn r s (mc σ r τ) ∧ Sgn r' s (mc σ r τ)) ∧ (r = r' → τ = τ') := by
  rw [main_place, main_place] at e
  obtain ⟨e1, e2⟩ := D.PP_inj h (mc_used h σ hr τ) (mc_used h σ hr' τ') (main_valid σ hv) (main_valid σ hv') e
  refine ⟨⟨_, main_sgn σ r τ, ?_⟩, fun e3 => ?_⟩
  · rw [e1, e2]; exact main_sgn σ r' τ'
  · subst e3
    obtain ⟨e4, e5⟩ := cor_inj (h.ok r hr) e1
    exact tag_eq σ τ τ' (Prod.ext e4 e5) e2

/-- A main place is not a place in an auxiliary row. -/
lemma main_j (σ : Bool) {r r'} (hr : r ∈ l) (hr' : r' ∈ l) {τ : Tag} (hv : Valid r τ) {x : X} (hx : x ∈ KK D.imC D.y r')
    (e : (D.ro r τ, D.co σ r τ) = (D.jj r', x)) : False := by
  rw [main_place] at e
  have hu := mc_used h σ hr τ
  have hv := main_valid σ hv
  generalize mc σ r τ = q at *
  generalize mnu σ τ = ν at *
  by_cases hq : IsReal q
  · have e1 := hv.resolve_right (not_not.2 hq)
    subst e1
    obtain ⟨⟨a, s⟩, h1, h2⟩ : ∃ q', q = q' ∧ IsReal q' := ⟨q, rfl, hq⟩
    subst h1
    obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 h2.1
    obtain ⟨z, rfl⟩ := Sum.isLeft_iff.1 h2.2
    obtain ⟨r₁, hr₁, hc⟩ := mem_Used.1 hu
    have e2 : D.PP (Sum.inl i, Sum.inl z) 0 = (i, z) := by
      change D.P1 _ = _
      unfold P1 cc
      rw [if_pos hq, D.imR_inl, D.imC_inl]
    have h3 := (D.j_free r' hr' x hx).1
    rw [← e, e2] at h3
    have := h.sign r₁ hr₁ i z
    rcases mem_corners.1 hc with h4 | h4
    · rw [this.1 h4] at h3; norm_num at h3
    · rw [this.2 h4] at h3; norm_num at h3
  · have hf : q ∈ FU l := mem_filter.2 ⟨hu, hq⟩
    have pr := D.j_priv r' hr' x hx q hf
    fin_cases ν
    · change D.P1 q = _ at e
      unfold P1 cc at e
      rw [if_neg hq] at e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact (pr.1 e2).1 e1.symm
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (show D.P2 q = _ from e)
      exact (pr.1 e2).2 e1.symm
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (show D.P3 q = _ from e)
      exact pr.2 e2 e1.symm

lemma j_j (σ : Bool) {r r'} (hr : r ∈ l) (hr' : r' ∈ l) {τ τ' : Tag} (hv : Valid r τ) (hv' : Valid r' τ')
    (e : (D.jj r, D.co σ r τ) = (D.jj r', D.co σ r' τ')) : r = r' ∧ τ = τ' := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have e3 : r = r' := by
    by_contra hne
    exact D.j_ne r hr r' hr' hne _ (D.co_KK σ hv) (by rw [e2]; exact D.co_KK σ hv') e1
  subst e3
  exact ⟨rfl, D.co_inj h σ hr hv hv' e2⟩

/-- A rectangle of the final list determines `r` and the row. -/
lemma fin_inj {r r'} (hr : r ∈ l) (hr' : r' ∈ l) {τ τ' : Tag} (hv : Valid r τ) (hv' : Valid r' τ')
    (e : D.fin r τ = D.fin r' τ') : r = r' ∧ τ = τ' :=
  D.j_j h false hr hr' hv hv' (congrArg Prod.snd e)

lemma ro_ne_jj {r} (hr : r ∈ l) (τ : Tag) : D.ro r τ ≠ D.jj r := by
  have := D.j_row r hr
  rcases τ with β | ⟨β, γ⟩
  · cases β
    exacts [this.2.1.symm, this.1.symm]
  · exact (this.2.2 _ (cor_mem r β γ)).symm

/-! ## Rectangles, signs, forbidden places -/

lemma fin_ok {r} (hr : r ∈ l) {τ : Tag} (hv : Valid r τ) : (D.fin r τ).Ok := ⟨D.ro_ne_jj h hr τ, D.po_ne h hr hv⟩

lemma fin_sign {r} (hr : r ∈ l) {τ : Tag} (hv : Valid r τ) (σ : Bool) {p : J × X} (hp : Sgn (D.fin r τ) σ p) :
    sg p ≠ (if σ then -1 else 1) ∧ p ∉ Φ := by
  have fr : ∀ p, Free sg Φ p → sg p ≠ (if σ then -1 else 1) ∧ p ∉ Φ := by
    intro p hp
    refine ⟨?_, hp.2⟩
    rw [hp.1]
    split_ifs <;> norm_num
  rcases (D.sgn_fin σ r τ p).1 hp with rfl | rfl
  · have hs := main_sgn σ r τ
    have hu := mc_used h σ hr τ
    have hv := main_valid σ hv
    rw [main_place]
    generalize mc σ r τ = q at *
    generalize mnu σ τ = ν at *
    by_cases hq : IsReal q
    · have e1 := hv.resolve_right (not_not.2 hq)
      subst e1
      obtain ⟨⟨a, s⟩, h1, h2⟩ : ∃ q', q = q' ∧ IsReal q' := ⟨q, rfl, hq⟩
      subst h1
      obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 h2.1
      obtain ⟨z, rfl⟩ := Sum.isLeft_iff.1 h2.2
      have e2 : D.PP (Sum.inl i, Sum.inl z) 0 = (i, z) := by
        change D.P1 _ = _
        unfold P1 cc
        rw [if_pos hq, D.imR_inl, D.imC_inl]
      rw [e2]
      have := h.sign r hr i z
      have hs : sg (i, z) = if σ then 1 else -1 := by
        cases σ
        exacts [this.2 hs, this.1 hs]
      constructor
      · rw [hs]; cases σ <;> decide
      · intro hp
        have h0 := h.out _ hp
        rw [hs] at h0
        split_ifs at h0 <;> norm_num at h0
    · have hf : q ∈ FU l := mem_filter.2 ⟨hu, hq⟩
      refine fr _ ?_
      fin_cases ν
      · change Free sg Φ (D.P1 q)
        unfold P1 cc
        rw [if_neg hq]; exact D.y_free q hf
      · exact (D.k_free q hf).1
      · exact (D.k_free q hf).2
  · exact fr _ (D.j_free r hr _ (D.co_KK (!σ) hv))

/-! ## Clean sublists -/

lemma list_clean {S : Finset (Rect (J ⊕ F) (X ⊕ Y))} (hS : S ⊆ l) (hc : Clean S) (σ : Bool) (p : J × X) :
    ((D.list S).filter fun ρ => Sgn ρ σ p).card ≤ 1 := by
  refine card_le_one.2 fun ρ h1 ρ' h2 => ?_
  obtain ⟨h1, s1⟩ := mem_filter.1 h1
  obtain ⟨h2, s2⟩ := mem_filter.1 h2
  obtain ⟨r, hr, τ, hv, rfl⟩ := D.mem_list.1 h1
  obtain ⟨r', hr', τ', hv', rfl⟩ := D.mem_list.1 h2
  suffices r = r' ∧ τ = τ' by rw [this.1, this.2]
  rcases (D.sgn_fin σ r τ p).1 s1 with e1 | e1 <;> rcases (D.sgn_fin σ r' τ' p).1 s2 with e2 | e2
  · obtain ⟨⟨s, h3, h4⟩, h5⟩ := D.main_main h σ (hS hr) (hS hr') hv hv' (e1.symm.trans e2)
    have e3 : r = r' := by
      have := hc (mc σ r τ)
      cases s
      · exact card_le_one.1 this.2 _ (mem_filter.2 ⟨hr, h3⟩) _ (mem_filter.2 ⟨hr', h4⟩)
      · exact card_le_one.1 this.1 _ (mem_filter.2 ⟨hr, h3⟩) _ (mem_filter.2 ⟨hr', h4⟩)
    exact ⟨e3, h5 e3⟩
  · exact (D.main_j h σ (hS hr) (hS hr') hv (D.co_KK (!σ) hv') (e1.symm.trans e2)).elim
  · exact (D.main_j h σ (hS hr') (hS hr) hv' (D.co_KK (!σ) hv) (e2.symm.trans e1)).elim
  · exact D.j_j h (!σ) (hS hr) (hS hr') hv hv' (e1.symm.trans e2)

/-! ## The sum -/

omit h in
/-- The matrix of the path which replaces `q`. -/
def MM (q : (J ⊕ F) × (X ⊕ Y)) (p : J × X) : ℤ :=
  (if p = D.P1 q then 1 else 0) + if IsReal q then 0 else (if p = D.P3 q then 1 else 0) - if p = D.P2 q then 1 else 0

omit h in
lemma fin_ent (r : Rect (J ⊕ F) (X ⊕ Y)) (τ : Tag) (p : J × X) : (D.fin r τ).ent p =
    (ind p.1 (D.ro r τ) - ind p.1 (D.jj r)) * (ind p.2 (D.po r τ) - ind p.2 (D.ne r τ)) := rfl

omit h in
lemma MM_eq (q : (J ⊕ F) × (X ⊕ Y)) (p : J × X) : D.MM q p = ind p.1 (D.imR q.1) * ind p.2 (D.cc q) +
    if IsReal q then 0 else ind p.1 (D.k q) * ind p.2 (D.imC q.2) - ind p.1 (D.k q) * ind p.2 (D.y q) := by
  unfold MM P1 P2 P3
  rw [ind_pair, ind_pair, ind_pair]

omit h in
/-- The sum of the rectangles of a circuit. -/
lemma sum_tags (r : Rect (J ⊕ F) (X ⊕ Y)) (p : J × X) :
    ∑ τ ∈ univ.filter (Valid r), (D.fin r τ).ent p =
      ∑ β : Bool, ∑ γ : Bool, (if β = γ then 1 else -1) * D.MM (cor r β γ) p := by
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have c1 : (cor r true true).2 = (cor r false true).2 := rfl
  have c2 : (cor r true false).2 = (cor r false false).2 := rfl
  have c3 : (cor r true true).1 = r.1.1 := rfl
  have c4 : (cor r true false).1 = r.1.1 := rfl
  have c5 : (cor r false true).1 = r.2.1 := rfl
  have c6 : (cor r false false).1 = r.2.1 := rfl
  simp only [Fintype.sum_bool, Valid, if_true, fin_ent, MM_eq, ro, po, ne, cc,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, reduceCtorEq, if_false, ite_not]
  by_cases h1 : IsReal (cor r true true) <;> by_cases h2 : IsReal (cor r true false) <;>
    by_cases h3 : IsReal (cor r false true) <;> by_cases h4 : IsReal (cor r false false) <;>
    (simp only [h1, h2, h3, h4, if_true, if_false, c1, c2, c3, c4, c5, c6]; ring)

lemma list_sum {S : Finset (Rect (J ⊕ F) (X ⊕ Y))} (hS : S ⊆ l) {E : J × X → ℤ} (hE : ∀ q, ∑ r ∈ S, r.ent q = ext E q)
    (p : J × X) : ∑ ρ ∈ D.list S, ρ.ent p = E p := by
  have s1 : ∑ ρ ∈ D.list S, ρ.ent p = ∑ r ∈ S, ∑ τ ∈ univ.filter (Valid r), (D.fin r τ).ent p := by
    unfold list
    rw [sum_biUnion]
    · refine sum_congr rfl fun r hr => sum_image fun τ hτ τ' hτ' e => ?_
      exact (D.fin_inj h (hS hr) (hS hr) (mem_filter.1 hτ).2 (mem_filter.1 hτ').2 e).2
    · intro r hr r' hr' hne
      refine disjoint_left.2 fun ρ h1 h2 => hne ?_
      obtain ⟨τ, hτ, rfl⟩ := mem_image.1 h1
      obtain ⟨τ', hτ', e⟩ := mem_image.1 h2
      exact (D.fin_inj h (hS hr) (hS hr') (mem_filter.1 hτ).2 (mem_filter.1 hτ').2 e.symm).1
  have s2 : ∀ r : Rect (J ⊕ F) (X ⊕ Y), ∑ τ ∈ univ.filter (Valid r), (D.fin r τ).ent p = ∑ q, r.ent q * D.MM q p := by
    intro r
    rw [sum_tags]
    simp only [ent_eq, sum_mul]
    refine Eq.symm ?_
    rw [sum_comm]
    refine sum_congr rfl fun β _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun γ _ => ?_
    rw [sum_eq_single (cor r β γ) (fun q _ hq => by rw [if_neg hq]; ring) (fun hn => absurd (mem_univ _) hn), if_pos rfl, mul_one]
  rw [s1, sum_congr rfl fun r _ => s2 r, sum_comm]
  simp only [← sum_mul, hE]
  -- only the real places remain
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have z1 : ∑ a : F, ∑ s : X ⊕ Y, ext E (Sum.inr a, s) * D.MM (Sum.inr a, s) p = 0 :=
    sum_eq_zero fun a _ => sum_eq_zero fun s _ => by
      have : ext E ((Sum.inr a, s) : (J ⊕ F) × (X ⊕ Y)) = 0 := by cases s <;> rfl
      rw [this, zero_mul]
  have z2 : ∀ i : J, ∑ s : X ⊕ Y, ext E ((Sum.inl i, s) : (J ⊕ F) × (X ⊕ Y)) * D.MM (Sum.inl i, s) p =
      ∑ x : X, E (i, x) * if p = (i, x) then 1 else 0 := by
    intro i
    rw [Fintype.sum_sum_type]
    have : ∑ s : Y, ext E ((Sum.inl i, Sum.inr s) : (J ⊕ F) × (X ⊕ Y)) * D.MM (Sum.inl i, Sum.inr s) p = 0 :=
      sum_eq_zero fun s _ => by
        have : ext E ((Sum.inl i, Sum.inr s) : (J ⊕ F) × (X ⊕ Y)) = 0 := rfl
        rw [this, zero_mul]
    rw [this, add_zero]
    refine sum_congr rfl fun x _ => ?_
    have hr : IsReal ((Sum.inl i, Sum.inl x) : (J ⊕ F) × (X ⊕ Y)) := ⟨rfl, rfl⟩
    have e1 : D.P1 (Sum.inl i, Sum.inl x) = (i, x) := by
      unfold P1 cc
      rw [if_pos hr, D.imR_inl, D.imC_inl]
    unfold MM
    rw [if_pos hr, e1, add_zero]
    rfl
  rw [z1, add_zero, sum_congr rfl fun i _ => z2 i, ← Fintype.sum_prod_type' fun i x => E (i, x) * if p = (i, x) then 1 else 0]
  simp

/-! ## Numbers of uses -/

lemma list_uses (σ : Bool) (p : J × X) : ((D.list l).filter fun ρ => Sgn ρ σ p).card ≤ c + 1 := by
  classical
  set U := (D.list l).filter fun ρ => Sgn ρ σ p with hU
  set U1 := U.filter fun ρ => ∃ r ∈ l, ∃ τ, Valid r τ ∧ D.fin r τ = ρ ∧ p = (D.ro r τ, D.co σ r τ) with hU1
  set U2 := U.filter fun ρ => ∃ r ∈ l, ∃ τ, Valid r τ ∧ D.fin r τ = ρ ∧ p = (D.jj r, D.co (!σ) r τ) with hU2
  have cov : U ⊆ U1 ∪ U2 := by
    intro ρ hρ
    obtain ⟨h1, h2⟩ := mem_filter.1 hρ
    obtain ⟨r, hr, τ, hv, rfl⟩ := D.mem_list.1 h1
    rcases (D.sgn_fin σ r τ p).1 h2 with e | e
    · exact mem_union_left _ (mem_filter.2 ⟨hρ, r, hr, τ, hv, rfl, e⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hρ, r, hr, τ, hv, rfl, e⟩)
  have c2 : U2.card ≤ 1 := by
    refine card_le_one.2 fun ρ h1 ρ' h2 => ?_
    obtain ⟨-, r, hr, τ, hv, rfl, e⟩ := mem_filter.1 h1
    obtain ⟨-, r', hr', τ', hv', rfl, e'⟩ := mem_filter.1 h2
    obtain ⟨h3, h4⟩ := D.j_j h (!σ) hr hr' hv hv' (e.symm.trans e')
    rw [h3, h4]
  have c1 : U1.card ≤ c := by
    rcases U1.eq_empty_or_nonempty with h0 | ⟨ρ₀, h0⟩
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨-, r₀, hr₀, τ₀, hv₀, rfl, e₀⟩ := mem_filter.1 h0
    refine le_trans ?_ (h.uses_le (mc σ r₀ τ₀))
    rw [uses_eq]
    refine card_le_card_of_forall_subsingleton
      (fun ρ r => ∃ τ, Valid r τ ∧ D.fin r τ = ρ ∧ p = (D.ro r τ, D.co σ r τ)) (fun ρ hρ => ?_) fun r hr => ?_
    · obtain ⟨-, r, hr, τ, hv, rfl, e⟩ := mem_filter.1 hρ
      obtain ⟨⟨s, -, h4⟩, -⟩ := D.main_main h σ hr₀ hr hv₀ hv (e₀.symm.trans e)
      exact ⟨r, mem_filter.2 ⟨hr, sgn_corners h4⟩, τ, hv, rfl, e⟩
    · rintro ρ ⟨-, τ, hv, rfl, e⟩ ρ' ⟨-, τ', hv', rfl, e'⟩
      have hr := (mem_filter.1 hr).1
      rw [(D.main_main h σ hr hr hv hv' (e.symm.trans e')).2 rfl]
  exact (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add c1 c2))

/-- A place, a sign and another row determine the rectangle. -/
lemma list_partner (σ : Bool) (p : J × X) (j : J) :
    ((D.list l).filter fun ρ => Sgn ρ σ p ∧ ρ.Rows p.1 j).card ≤ 1 := by
  refine card_le_one.2 fun ρ h1 ρ' h2 => ?_
  obtain ⟨h1, s1, t1⟩ := mem_filter.1 h1
  obtain ⟨h2, s2, t2⟩ := mem_filter.1 h2
  obtain ⟨r, hr, τ, hv, rfl⟩ := D.mem_list.1 h1
  obtain ⟨r', hr', τ', hv', rfl⟩ := D.mem_list.1 h2
  suffices r = r' ∧ τ = τ' by rw [this.1, this.2]
  rcases (D.sgn_fin σ r τ p).1 s1 with e1 | e1 <;> rcases (D.sgn_fin σ r' τ' p).1 s2 with e2 | e2
  · have other : ∀ r ∈ l, ∀ τ, p = (D.ro r τ, D.co σ r τ) → (D.fin r τ).Rows p.1 j → D.jj r = j := by
      intro r hr τ e t
      rcases t with ⟨-, t⟩ | ⟨-, t⟩
      · exact t
      · exact absurd (t.trans (congrArg Prod.fst e)).symm (D.ro_ne_jj h hr τ)
    have e3 := (other r hr τ e1 t1).trans (other r' hr' τ' e2 t2).symm
    have e4 : D.co σ r τ = D.co σ r' τ' := congrArg Prod.snd (e1.symm.trans e2)
    have e5 : r = r' := by
      by_contra hne
      exact D.j_ne r hr r' hr' hne _ (D.co_KK σ hv) (by rw [e4]; exact D.co_KK σ hv') e3
    exact ⟨e5, (D.main_main h σ hr hr' hv hv' (e1.symm.trans e2)).2 e5⟩
  · exact (D.main_j h σ hr hr' hv (D.co_KK (!σ) hv') (e1.symm.trans e2)).elim
  · exact (D.main_j h σ hr' hr hv' (D.co_KK (!σ) hv) (e2.symm.trans e1)).elim
  · exact D.j_j h (!σ) hr hr' hv hv' (e1.symm.trans e2)

/-! ## Rows and columns -/

/-- Where the places in use are. -/
lemma used_cases {i : J} {x : X} (hp : 0 < uses (D.list l) (i, x)) :
    (∃ q ∈ Used l, D.imR q.1 = i ∧ D.cc q = x) ∨ (∃ q ∈ FU l, D.k q = i ∧ (D.y q = x ∨ D.imC q.2 = x)) ∨
      ∃ r ∈ l, D.jj r = i ∧ x ∈ KK D.imC D.y r := by
  obtain ⟨ρ, hρ⟩ := card_pos.1 hp
  obtain ⟨h1, h2⟩ := mem_filter.1 hρ
  obtain ⟨r, hr, τ, hv, rfl⟩ := D.mem_list.1 h1
  obtain ⟨σ, hs⟩ : ∃ σ, Sgn (D.fin r τ) σ (i, x) := by
    rcases h2 with h2 | h2
    exacts [⟨true, h2⟩, ⟨false, h2⟩]
  rcases (D.sgn_fin σ r τ _).1 hs with e | e
  · rw [main_place] at e
    have hu := mc_used h σ hr τ
    have hv := main_valid σ hv
    generalize mc σ r τ = q at *
    generalize mnu σ τ = ν at *
    fin_cases ν
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (show (i, x) = D.P1 q from e)
      exact Or.inl ⟨q, hu, e1.symm, e2.symm⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (show (i, x) = D.P2 q from e)
      exact Or.inr (Or.inl ⟨q, mem_filter.2 ⟨hu, hv.resolve_left (by decide)⟩, e1.symm, Or.inl e2.symm⟩)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (show (i, x) = D.P3 q from e)
      exact Or.inr (Or.inl ⟨q, mem_filter.2 ⟨hu, hv.resolve_left (by decide)⟩, e1.symm, Or.inr e2.symm⟩)
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Or.inr (Or.inr ⟨r, hr, e1.symm, by rw [e2]; exact D.co_KK (!σ) hv⟩)

omit h in
lemma card_KK (r : Rect (J ⊕ F) (X ⊕ Y)) : (KK D.imC D.y r).card ≤ 6 := by
  refine (card_union_le _ _).trans ?_
  have h1 : ({D.imC r.1.2, D.imC r.2.2} : Finset X).card ≤ 2 := card_le_two
  have h2 : (((corners r).filter fun q => ¬IsReal q).image D.y).card ≤ 4 :=
    card_image_le.trans ((card_filter_le _ _).trans (card_corners r))
  omega

lemma list_row (i : J) : (univ.filter fun x => 0 < uses (D.list l) (i, x)).card ≤ 30 * A := by
  have cov : (univ.filter fun x => 0 < uses (D.list l) (i, x)) ⊆
      (((Used l).filter fun q => D.imR q.1 = i).image D.cc ∪ (l.filter fun r => D.jj r = i).biUnion fun r => KK D.imC D.y r) ∪
        (((FU l).filter fun q => D.k q = i).image D.y ∪ ((FU l).filter fun q => D.k q = i).image fun q => D.imC q.2) := by
    intro x hx
    rcases D.used_cases h (mem_filter.1 hx).2 with ⟨q, h1, h2, h3⟩ | ⟨q, h1, h2, h3 | h3⟩ | ⟨r, h1, h2, h3⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨q, mem_filter.2 ⟨h1, h2⟩, h3⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_image.2 ⟨q, mem_filter.2 ⟨h1, h2⟩, h3⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨q, mem_filter.2 ⟨h1, h2⟩, h3⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨r, mem_filter.2 ⟨h1, h2⟩, h3⟩))
  refine (card_le_card cov).trans ((card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans ?_))
  have a1 : (((Used l).filter fun q => D.imR q.1 = i).image D.cc).card ≤ 8 * A := card_image_le.trans (D.loadR i)
  have a2 : ((l.filter fun r => D.jj r = i).biUnion fun r => KK D.imC D.y r).card ≤ 2 * A * 6 :=
    (card_biUnion_le_card_mul _ _ 6 fun r _ => D.card_KK r).trans (Nat.mul_le_mul_right _ (D.j_load i))
  have a3 : (((FU l).filter fun q => D.k q = i).image D.y).card ≤ 5 * A := card_image_le.trans (D.k_load i)
  have a4 : (((FU l).filter fun q => D.k q = i).image fun q => D.imC q.2).card ≤ 5 * A := card_image_le.trans (D.k_load i)
  omega

lemma list_col (x : X) : (univ.filter fun i => 0 < uses (D.list l) (i, x)).card ≤ (30 + 5 * c) * A := by
  have cov : (univ.filter fun i => 0 < uses (D.list l) (i, x)) ⊆
      ((((Used l).filter fun q => D.imC q.2 = x).image fun q => D.imR q.1) ∪
        (((FU l).filter fun q => D.y q = x).image fun q => D.imR q.1)) ∪
      ((((FU l).filter fun q => D.y q = x).image D.k ∪ ((FU l).filter fun q => D.imC q.2 = x).image D.k) ∪
        (l.filter fun r => x ∈ KK D.imC D.y r).image D.jj) := by
    intro i hi
    rcases D.used_cases h (mem_filter.1 hi).2 with ⟨q, h1, h2, h3⟩ | ⟨q, h1, h2, h3 | h3⟩ | ⟨r, h1, h2, h3⟩
    · unfold cc at h3
      split_ifs at h3 with hq
      · exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨q, mem_filter.2 ⟨h1, h3⟩, h2⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨q, mem_filter.2 ⟨mem_filter.2 ⟨h1, hq⟩, h3⟩, h2⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_image.2 ⟨q, mem_filter.2 ⟨h1, h3⟩, h2⟩)))
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨q, mem_filter.2 ⟨h1, h3⟩, h2⟩)))
    · exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨r, mem_filter.2 ⟨h1, h3⟩, h2⟩))
  refine (card_le_card cov).trans ((card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _)
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))).trans ?_))
  have a1 : (((Used l).filter fun q => D.imC q.2 = x).image fun q => D.imR q.1).card ≤ 8 * A :=
    card_image_le.trans (D.loadC x)
  have a2 : (((FU l).filter fun q => D.y q = x).image fun q => D.imR q.1).card ≤ 5 * A := card_image_le.trans (D.y_load x)
  have a3 : (((FU l).filter fun q => D.y q = x).image D.k).card ≤ 5 * A := card_image_le.trans (D.y_load x)
  have a4 : (((FU l).filter fun q => D.imC q.2 = x).image D.k).card ≤ 8 * A :=
    card_image_le.trans ((card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (D.loadC x))
  have a5 : ((l.filter fun r => x ∈ KK D.imC D.y r).image D.jj).card ≤ (4 + 5 * c) * A := card_image_le.trans (D.col_load x)
  have e1 : (4 + 5 * c) * A = 4 * A + 5 * (c * A) := by ring
  have e2 : (30 + 5 * c) * A = 30 * A + 5 * (c * A) := by ring
  rw [e1] at a5
  rw [e2]
  omega

end Data

end Groups.RectProof
