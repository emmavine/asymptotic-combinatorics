module

public import RuskeySavage.Levels.PlaceRoles

@[expose] public section

/-!
# The rows of the lists 1 to 4 as tests

`rowL t` is a set of rows of a list 1, 2 or 3 with prescribed roles; `rowG t` is a set of rows of a list 4 with the
roles of a sector. Both satisfy the hypotheses of `rows_places` (`rowL_ok`, `rowG_ok`), and they are empty or large.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset SimpleGraph RuskeySavage Combined Combined.Proofs Combined.Skel
open Classical

variable {n : ℕ} {k : ℕ}

/-- A set of rows of positions with prescribed roles. -/
structure RowT (n k : ℕ) (L : Type) where
  S : Finset L
  f : Fin 3 → L → V n
  ρ : L → Fin 3 → Bool × ZMod k

/-- The hypotheses of `rows_places`. -/
structure RowT.OK {ι T L : Type} (r : RowT n k L) (P : Finset (Sym2 (V n))) (priv : V n → Bool) (pc : Place n → ι)
    (R : RoleSys ι T k) : Prop where
  hf : ∀ j, Function.Injective (r.f j)
  hact : ∀ s ∈ r.S, ∀ j, Active P (pv priv (r.f j s)) ∧ pc (pv priv (r.f j s)) ∉ R.rest
  hdif : ∀ s ∈ r.S, ∀ j j', ¬ SamePiece P (pv priv (r.f j s)) (pv priv (r.f j' s))
  hρ : ∀ s ∈ r.S, ∀ j j', r.f j s = r.f j' s → r.ρ s j = r.ρ s j'

/-- Index of a local test: position, two directions, three roles, number of the list. -/
abbrev TL (n k : ℕ) := V n × (Fin n × Fin n × (Fin 3 → Bool × ZMod k) × Fin 3)

/-- Index of a global test: sector and direction. -/
abbrev TG (n k : ℕ) := Sct k × Fin n

/-- List 1. -/
noncomputable def row₁ (A : V n → Finset (V n)) (x : V n) (ρ : Bool × ZMod k) : RowT n k (Fin n) :=
  ⟨univ.filter fun s => fl s x ∈ A x, fun _ s => fl s x, fun _ _ => ρ⟩

/-- List 2, for a good pair. -/
noncomputable def row₂ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (W : Sym2 (Place n) → ℝ) (priv : V n → Bool)
    (A : V n → Finset (V n)) (x : V n) (i : Fin n) (ρ ρ' : Bool × ZMod k) : RowT n k (Fin n) :=
  ⟨if GoodPair M o i x then (list2 M o i x).filter fun j => fl j x ∈ A x ∧ fl i (fl j x) ∈ A (fl i x) ∧
      W s((fl j x, priv (fl j x)), (fl i (fl j x), priv (fl i (fl j x)))) ≠ 0 else ∅,
    ![fun s => fl s x, fun s => fl i (fl s x), fun s => fl s x], fun _ => ![ρ, ρ', ρ]⟩

/-- List 3. -/
noncomputable def row₃ (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n))
    (priv : V n → Bool) (A : V n → Finset (V n)) (x : V n) (i i' : Fin n) (ρ : Fin 3 → Bool × ZMod k) :
    RowT n k (Fin n) :=
  ⟨if i ≠ i' ∧ fl i x ∈ A x ∧ fl i' x ∈ A x then (list3 M o i i' x).filter fun j =>
      (fl j (fl i x) ∈ Prot ∧ fl j x ∈ Prot ∧ fl j (fl i' x) ∈ Prot) ∧
      W s((fl i x, priv (fl i x)), (fl j (fl i x), priv (fl j (fl i x)))) ≠ 0 ∧
      W s((fl j (fl i x), priv (fl j (fl i x))), (fl j x, priv (fl j x))) ≠ 0 ∧
      W s((fl j x, priv (fl j x)), (fl j (fl i' x), priv (fl j (fl i' x)))) ≠ 0 ∧
      W s((fl j (fl i' x), priv (fl j (fl i' x))), (fl i' x, priv (fl i' x))) ≠ 0 else ∅,
    ![fun s => fl s (fl i x), fun s => fl s x, fun s => fl s (fl i' x)], fun _ => ρ⟩

/-- Local tests. -/
noncomputable def rowL (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n))
    (priv : V n → Bool) (A : V n → Finset (V n)) (t : TL n k) : RowT n k (Fin n) :=
  if t.2.2.2.2 = 0 then row₁ A t.1 (t.2.2.2.1 0) else
    if t.2.2.2.2 = 1 then row₂ M o W priv A t.1 t.2.1 (t.2.2.2.1 0) (t.2.2.2.1 1)
    else row₃ M o W Prot priv A t.1 t.2.1 t.2.2.1 t.2.2.2.1

/-- Global tests: rows of a list 4, with the roles of a sector. -/
noncomputable def rowG (M : Finset (Sym2 (V n))) (o : Option (Fin n)) (W : Sym2 (Place n) → ℝ) (Prot : Finset (V n))
    (priv : V n → Bool) (t : TG n k) : RowT n k (V n) :=
  ⟨if t.2 ∈ hdirs o ∧ (o = none → t.1.2.1 = false) then (list4 M o t.1.2.1 t.2).filter fun x =>
      x ∈ Prot ∧ fl t.2 x ∈ Prot ∧ W s((x, priv x), (fl t.2 x, priv (fl t.2 x))) ≠ 0 else ∅,
    ![fun x => x, fun x => fl t.2 x, fun x => x],
    fun x => ![secρ t.1 (decide (IsEvenV x)), secρ t.1 (decide (IsEvenV (fl t.2 x))),
      secρ t.1 (decide (IsEvenV x))]⟩

/-! ## The hypotheses hold -/

section OK

variable {ι : Type} [Fintype ι] {a B C t₁ t₄ : ℝ} {M : Finset (Sym2 (V n))} {o : Option (Fin n)}
  {P : Finset (Sym2 (V n))} {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)} {priv : V n → Bool}
  {A : V n → Finset (V n)} {pa pb : ι → Place n} {R : RoleSys ι (Bool × Bool) k} {N₁ : ℕ} {c : ℝ}
  {pc : Place n → ι} {sn : Place n → Bool}
  (hQ : Prep a B C t₁ t₄ k M o P W Prot priv A pa pb R N₁ c) (hc : Coords P pa pb pc sn)

lemma three_cases {Φ : Fin 3 → Fin 3 → Prop} (h00 : Φ 0 0) (h11 : Φ 1 1) (h22 : Φ 2 2) (h01 : Φ 0 1) (h10 : Φ 1 0)
    (h02 : Φ 0 2) (h20 : Φ 2 0) (h12 : Φ 1 2) (h21 : Φ 2 1) : ∀ j j', Φ j j' := by
  intro j j'
  fin_cases j <;> fin_cases j' <;> assumption

lemma three_one {Φ : Fin 3 → Prop} (h0 : Φ 0) (h1 : Φ 1) (h2 : Φ 2) : ∀ j, Φ j := by
  intro j; fin_cases j <;> assumption

lemma not_same_self (p : Place n) : ¬ SamePiece P p p := fun h => h.2.2.1 rfl

include hQ hc

/-- A protected place is active and not in the last group. -/
lemma prot_ok {y : V n} (hy : y ∈ Prot) : Active P (pv priv y) ∧ pc (pv priv y) ∉ R.rest := by
  have h1 : Active P (pv priv y) := hQ.wire.prot_active y hy
  refine ⟨h1, hQ.prot (pc (pv priv y)) (sn (pv priv y)) ?_⟩
  rw [hc.eq _ h1]; exact hy

omit hc in
lemma link_not_same {p q : Place n} (h : W s(p, q) ≠ 0) : ¬ SamePiece P p q ∧ ¬ SamePiece P q p :=
  ⟨(hQ.wire.link _ _ h).2.2.2, fun h' => (hQ.wire.link _ _ h).2.2.2 h'.symm⟩

lemma row₁_ok (x : V n) (ρ : Bool × ZMod k) : (row₁ A x ρ).OK P priv pc R where
  hf _ := fl_inj_left x
  hact s hs _ := prot_ok hQ hc (hQ.wire.A_sub x _ (mem_filter.1 hs).2).1
  hdif _ _ _ _ := not_same_self _
  hρ _ _ _ _ _ := rfl

lemma row₂_ok (x : V n) (i : Fin n) (ρ ρ' : Bool × ZMod k) : (row₂ M o W priv A x i ρ ρ').OK P priv pc R := by
  have hS : ∀ s ∈ (row₂ M o W priv A x i ρ ρ').S, fl s x ∈ A x ∧ fl i (fl s x) ∈ A (fl i x) ∧
      W s(pv priv (fl s x), pv priv (fl i (fl s x))) ≠ 0 := by
    intro s hs
    unfold row₂ at hs
    simp only at hs
    split_ifs at hs with h
    · exact (mem_filter.1 hs).2
    · exact absurd hs (notMem_empty _)
  have hi2 : Function.Injective fun s : Fin n => fl i (fl s x) := fun s s' h =>
    fl_inj_left x (fl_injective i h)
  refine ⟨three_one (fl_inj_left x) hi2 (fl_inj_left x), fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hS s hs
    have g1 := prot_ok hQ hc (hQ.wire.A_sub x _ h1).1
    have g2 := prot_ok hQ hc (hQ.wire.A_sub _ _ h2).1
    exact three_one g1 g2 g1
  · obtain ⟨-, -, h3⟩ := hS s hs
    obtain ⟨g1, g2⟩ := link_not_same hQ h3
    exact three_cases (not_same_self _) (not_same_self _) (not_same_self _) g1 g2 (not_same_self _)
      (not_same_self _) g2 g1
  · have hne : fl i (fl s x) ≠ fl s x := RuskeySavage.flip_ne i _
    exact three_cases (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => absurd h.symm hne)
      (fun h => absurd h hne) (fun _ => rfl) (fun _ => rfl) (fun h => absurd h hne) fun h => absurd h.symm hne

lemma row₃_ok (hMQ : ∀ e ∈ M, e ∈ (Q n).edgeSet) (x : V n) (i i' : Fin n) (ρ : Fin 3 → Bool × ZMod k) :
    (row₃ M o W Prot priv A x i i' ρ).OK P priv pc R := by
  have hS : ∀ s ∈ (row₃ M o W Prot priv A x i i' ρ).S, (i ≠ i' ∧ fl i x ∈ A x ∧ fl i' x ∈ A x) ∧
      (fl s (fl i x) ∈ Prot ∧ fl s x ∈ Prot ∧ fl s (fl i' x) ∈ Prot) ∧
      W s(pv priv (fl s (fl i x)), pv priv (fl s x)) ≠ 0 ∧
      W s(pv priv (fl s x), pv priv (fl s (fl i' x))) ≠ 0 := by
    intro s hs
    unfold row₃ at hs
    simp only at hs
    split_ifs at hs with h
    · obtain ⟨-, h1, -, h2, h3, -⟩ := mem_filter.1 hs
      exact ⟨h, h1, h2, h3⟩
    · exact absurd hs (notMem_empty _)
  refine ⟨three_one (fl_inj_left _) (fl_inj_left _) (fl_inj_left _), fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨-, ⟨h1, h2, h3⟩, -⟩ := hS s hs
    exact three_one (prot_ok hQ hc h1) (prot_ok hQ hc h2) (prot_ok hQ hc h3)
  · obtain ⟨⟨h0, h1, h2⟩, ⟨p1, p2, p3⟩, h4, h5⟩ := hS s hs
    obtain ⟨g1, g2⟩ := link_not_same hQ h4
    obtain ⟨g3, g4⟩ := link_not_same hQ h5
    -- the two extreme positions are at distance two
    have hne : fl s (fl i x) ≠ fl s (fl i' x) := fun h => h0 (fl_inj_left x (fl_injective s h))
    have key : ∀ q q' : Bool, ¬ SamePiece P (fl s (fl i x), q) (fl s (fl i' x), q') := by
      intro q q' h
      have hr : regBit o (fl s (fl i x)) = regBit o (fl s (fl i' x)) := by
        obtain ⟨-, i₁, e1, d1⟩ := hQ.wire.A_sub x _ h1
        obtain ⟨-, i₂, e2, d2⟩ := hQ.wire.A_sub x _ h2
        have r1 := Wiring.reg_eq hQ.wire h4
        have r2 := Wiring.reg_eq hQ.wire h5
        exact r1.trans r2
      have h6 := hMQ _ (hQ.wire.prot_pair _ p1 _ p3 hne hr h.2.2.2)
      have h7 := sgn_adj (show (Q n).Adj _ _ from h6)
      rw [sgn_fl, sgn_fl, sgn_fl, sgn_fl] at h7
      have h8 : sgn x = 0 := by linarith
      unfold sgn at h8
      split_ifs at h8 <;> norm_num at h8
    exact three_cases (not_same_self _) (not_same_self _) (not_same_self _) g1 g2 (key _ _)
      (fun h => key _ _ h.symm) g3 g4
  · obtain ⟨⟨h0, -, -⟩, -⟩ := hS s hs
    have e1 : fl s (fl i x) ≠ fl s x := fun h => RuskeySavage.flip_ne i x (fl_injective s h)
    have e2 : fl s (fl i' x) ≠ fl s x := fun h => RuskeySavage.flip_ne i' x (fl_injective s h)
    have e3 : fl s (fl i x) ≠ fl s (fl i' x) := fun h => h0 (fl_inj_left x (fl_injective s h))
    exact three_cases (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => absurd h e1)
      (fun h => absurd h.symm e1) (fun h => absurd h e3) (fun h => absurd h.symm e3) (fun h => absurd h.symm e2)
      fun h => absurd h e2

/-- **Local tests.** -/
lemma rowL_ok (hMQ : ∀ e ∈ M, e ∈ (Q n).edgeSet) (t : TL n k) :
    (rowL M o W Prot priv A t).OK P priv pc R := by
  unfold rowL
  split_ifs
  exacts [row₁_ok hQ hc _ _, row₂_ok hQ hc _ _ _ _, row₃_ok hQ hc hMQ _ _ _ _]

/-- **Global tests.** -/
lemma rowG_ok (t : TG n k) : (rowG M o W Prot priv t).OK P priv pc R := by
  have hS : ∀ x ∈ (rowG M o W Prot priv t).S, x ∈ Prot ∧ fl t.2 x ∈ Prot ∧
      W s(pv priv x, pv priv (fl t.2 x)) ≠ 0 := by
    intro x hx
    unfold rowG at hx
    simp only at hx
    split_ifs at hx with h
    · exact (mem_filter.1 hx).2
    · exact absurd hx (notMem_empty _)
  refine ⟨three_one Function.injective_id (fl_injective _) Function.injective_id, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hS x hx
    exact three_one (prot_ok hQ hc h1) (prot_ok hQ hc h2) (prot_ok hQ hc h1)
  · obtain ⟨g1, g2⟩ := link_not_same hQ (hS x hx).2.2
    exact three_cases (not_same_self _) (not_same_self _) (not_same_self _) g1 g2 (not_same_self _)
      (not_same_self _) g2 g1
  · have hne : fl t.2 x ≠ x := RuskeySavage.flip_ne _ _
    exact three_cases (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => absurd h.symm hne)
      (fun h => absurd h hne) (fun _ => rfl) (fun _ => rfl) (fun h => absurd h hne) fun h => absurd h.symm hne

omit hc in
/-- A local test is empty or has at least `t₁` rows. -/
lemma rowL_large (t : TL n k) : (rowL M o W Prot priv A t).S = ∅ ∨ t₁ ≤ (rowL M o W Prot priv A t).S.card := by
  have hW := hQ.wire
  unfold rowL
  split_ifs
  · right
    refine (hW.A_card t.1).trans ?_
    have h1 : A t.1 ⊆ (univ.filter fun s => fl s t.1 ∈ A t.1).image fun s => fl s t.1 := by
      intro y hy
      obtain ⟨-, i, rfl, -⟩ := hW.A_sub _ y hy
      exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hy⟩, rfl⟩
    exact_mod_cast (card_le_card h1).trans card_image_le
  · unfold row₂
    simp only
    split_ifs with h
    · exact Or.inr (hW.list2 _ _ h)
    · exact Or.inl rfl
  · unfold row₃
    simp only
    split_ifs with h
    · exact Or.inr (hW.list3 _ _ _ h.1 h.2.1 h.2.2)
    · exact Or.inl rfl

omit hc in
lemma rowG_large (t : TG n k) : (rowG M o W Prot priv t).S = ∅ ∨ t₄ ≤ (rowG M o W Prot priv t).S.card := by
  unfold rowG
  simp only
  split_ifs with h
  · exact Or.inr (hQ.wire.list4 _ _ h.1)
  · exact Or.inl rfl

end OK

/-- The positions of a local row are close to its index. -/
lemma rowL_near {M : Finset (Sym2 (V n))} {o : Option (Fin n)} {W : Sym2 (Place n) → ℝ} {Prot : Finset (V n)}
    {priv : V n → Bool} {A : V n → Finset (V n)} (t : TL n k) (j : Fin 3) (s : Fin n) :
    ∃ a b : Fin n, t.1 = fl a (fl b ((rowL M o W Prot priv A t).f j s)) ∨
      t.1 = fl a ((rowL M o W Prot priv A t).f j s) := by
  unfold rowL
  split_ifs
  · exact ⟨s, s, Or.inr (fl_fl s _).symm⟩
  · have h0 : ∃ a b : Fin n, t.1 = fl a (fl b (fl s t.1)) ∨ t.1 = fl a (fl s t.1) := ⟨s, s, Or.inr (fl_fl s _).symm⟩
    have h1 : ∃ a b : Fin n, t.1 = fl a (fl b (fl t.2.1 (fl s t.1))) ∨ t.1 = fl a (fl t.2.1 (fl s t.1)) :=
      ⟨s, t.2.1, Or.inl (by rw [fl_fl, fl_fl])⟩
    revert j
    exact three_one h0 h1 h0
  · have h0 : ∀ i : Fin n, ∃ a b : Fin n, t.1 = fl a (fl b (fl s (fl i t.1))) ∨ t.1 = fl a (fl s (fl i t.1)) :=
      fun i => ⟨i, s, Or.inl (by rw [fl_fl, fl_fl])⟩
    have h1 : ∃ a b : Fin n, t.1 = fl a (fl b (fl s t.1)) ∨ t.1 = fl a (fl s t.1) := ⟨s, s, Or.inr (fl_fl s _).symm⟩
    revert j
    exact three_one (h0 _) h1 (h0 _)

end Combined.Lev
