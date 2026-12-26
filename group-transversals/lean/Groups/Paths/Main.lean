module

public import Groups.Paths.Cells

/-!
# `PathsAbelian`
-/

@[expose] public section

namespace Groups.PathsProof

open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## Probability -/

theorem single_le {k : ℕ} (ev : Om G k → Prop) [DecidablePred ev] (i : Fin k ⊕ Fin k) (g : Om G k → G)
    (ind : ∀ ω z, g (Function.update ω i z) = g ω) (h : ∀ ω, ev ω → ω i = g ω) :
    (univ.filter ev).card * Fintype.card G ≤ Fintype.card (Om G k) := by
  rw [← count_one i g ind]
  refine Nat.mul_le_mul_right _ (card_le_card fun ω hω => ?_)
  exact mem_filter.2 ⟨mem_univ _, h ω (mem_filter.1 hω).2⟩

theorem union_le {α I : Type} [Fintype α] [Fintype I] [DecidableEq α] (S : Finset α) (E : I → Finset α) (m B : ℕ)
    (sub : S ⊆ univ.biUnion E) (h : ∀ i, (E i).card * m ≤ B) : S.card * m ≤ Fintype.card I * B := by
  refine (Nat.mul_le_mul_right m ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul, ← card_univ, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun i _ => h i

section Probability

variable {k : ℕ} {e f : Fin k → (abModel G).Cell} {s : Fin k → Fin 3} (Z : Cyc (zz e f s) univ)

theorem RR_inr (ω : Om G k) (i : Fin k) (z : G) (p : Fin k × Fin 5) :
    RR e f s Z (Function.update ω (.inr i) z) p = RR e f s Z ω p := by
  have l : lam e f s Z (Function.update ω (.inr i) z) p.1 = lam e f s Z ω p.1 := by
    unfold lam
    rw [Function.update_of_ne (by simp)]
  unfold RR
  rw [l]

theorem ff_inr (ω : Om G k) (i l : Fin k) (ne : l ≠ i) (z : G) :
    ff (Function.update ω (.inr i) z) l = ff ω l := by
  unfold ff
  rw [Function.update_of_ne (by simpa using ne)]

/-- An inner vertex with a prescribed value determines `f`. -/
theorem ev_ww {ev : Om G k → Prop} [DecidablePred ev] (p : Fin k × Fin 5) (val : Om G k → G)
    (ind : ∀ ω z, val (Function.update ω (.inr p.1) z) = val ω) (h : ∀ ω, ev ω → ww e f s Z ω p = val ω) :
    (univ.filter ev).card * Fintype.card G ≤ Fintype.card (Om G k) := by
  refine single_le ev (.inr p.1) (fun ω => if sg p.2 then val ω - RR e f s Z ω p else RR e f s Z ω p - val ω)
    (fun ω z => by simp only [ind, RR_inr]) fun ω he => ?_
  have a := h ω he
  unfold ww ff at a
  split_ifs at a ⊢
  · rw [← a]; abel
  · rw [← a]; abel

theorem ev_lam {ev : Om G k → Prop} [DecidablePred ev] (l : Fin k) (z : G) (h : ∀ ω, ev ω → lam e f s Z ω l = z) :
    (univ.filter ev).card * Fintype.card G ≤ Fintype.card (Om G k) := by
  refine single_le ev (.inl (Z.rep l)) (fun _ => z + Z.off l) (fun _ _ => rfl) fun ω he => ?_
  have a := h ω he
  unfold lam at a
  rw [← a]; abel

theorem ev_ff {ev : Om G k → Prop} [DecidablePred ev] (l : Fin k) (z : G) (h : ∀ ω, ev ω → ff ω l = z) :
    (univ.filter ev).card * Fintype.card G ≤ Fintype.card (Om G k) :=
  single_le ev (.inr l) (fun _ => z) (fun _ _ => rfl) h

theorem ev_two {ev : Om G k → Prop} [DecidablePred ev] (l l' : Fin k) (z z' : G)
    (h : ∀ ω, ev ω → lam e f s Z ω l = z ∧ ff ω l' = z') :
    (univ.filter ev).card * Fintype.card G ^ 2 ≤ Fintype.card (Om G k) := by
  have ne : (Sum.inl (Z.rep l) : Fin k ⊕ Fin k) ≠ .inr l' := by simp
  rw [← count_two _ _ ne (z + Z.off l) z']
  refine Nat.mul_le_mul_right _ (card_le_card fun ω hω => ?_)
  obtain ⟨a, b⟩ := h ω (mem_filter.1 hω).2
  refine mem_filter.2 ⟨mem_univ _, ?_, b⟩
  unfold lam at a
  rw [← a]; abel

theorem ev_false {ev : Om G k → Prop} [DecidablePred ev] (h : ∀ ω, ¬ev ω) :
    (univ.filter ev).card * Fintype.card G ≤ Fintype.card (Om G k) := by
  rw [filter_eq_empty_iff.2 fun ω _ => h ω, card_empty, Nat.zero_mul]
  exact Nat.zero_le _

theorem bad_inner (H : Hyps e f s) (p p' : Fin k × Fin 5) :
    (univ.filter fun ω => NN e f s Z ω p = NN e f s Z ω p' ∧ p ≠ p').card * Fintype.card G ≤
      Fintype.card (Om G k) := by
  obtain ⟨l, t⟩ := p
  obtain ⟨l', t'⟩ := p'
  by_cases ll : l = l'
  swap
  · refine ev_ww Z (l, t) (fun ω => ww e f s Z ω (l', t')) (fun ω z => ?_) fun ω h => (Prod.mk.inj h.1).2
    unfold ww
    rw [RR_inr, ff_inr ω l l' (Ne.symm ll)]
  subst ll
  have a : aa e l = xx e s l + uu e s l := by
    unfold aa xx uu
    rw [← nam_two (s l), mk_nam (H.s2 l)]
  have d : dd f l = yy f s l + vv f s l := by
    unfold dd yy vv
    rw [← nam_two (s l), mk_nam (H.s2 l)]
  have ad : aa e l ≠ dd f l := ne_ef H 2 l l
  have uv : uu e s l ≠ vv f s l := ne_ef H _ l l
  have xy : xx e s l ≠ yy f s l := ne_ef H _ l l
  have odd : ∀ ω : Om G k, ww e f s Z ω (l, 1) = ww e f s Z ω (l, 3) → lam e f s Z ω l = aa e l := by
    intro ω h
    have w1 : ww e f s Z ω (l, 1) = -ff ω l + (dd f l + uu e s l) := by simp [ww, sg, RR]
    have w3 : ww e f s Z ω (l, 3) = -ff ω l + (lam e f s Z ω l - aa e l + dd f l + uu e s l) := by simp [ww, sg, RR]
    rw [w1, w3] at h
    have h := add_left_cancel h
    have : lam e f s Z ω l - aa e l = 0 := by
      have q : lam e f s Z ω l - aa e l = (lam e f s Z ω l - aa e l + dd f l + uu e s l) - (dd f l + uu e s l) := by
        abel
      rw [q, ← h, sub_self]
    exact sub_eq_zero.1 this
  have w0 : ∀ ω : Om G k, ww e f s Z ω (l, 0) = ff ω l + -uu e s l := fun ω => by simp [ww, sg, RR]
  have w2 : ∀ ω : Om G k, ww e f s Z ω (l, 2) = ff ω l + (aa e l - dd f l - uu e s l) := fun ω => by simp [ww, sg, RR]
  have w4 : ∀ ω : Om G k, ww e f s Z ω (l, 4) = ff ω l + -vv f s l := fun ω => by simp [ww, sg, RR]
  have e02 : ∀ ω : Om G k, ww e f s Z ω (l, 0) ≠ ww e f s Z ω (l, 2) := by
    intro ω h
    rw [w0, w2] at h
    have h := add_left_cancel h
    refine ad (sub_eq_zero.1 ?_)
    have q : aa e l - dd f l = (aa e l - dd f l - uu e s l) + uu e s l := by abel
    rw [q, ← h, neg_add_cancel]
  have e04 : ∀ ω : Om G k, ww e f s Z ω (l, 0) ≠ ww e f s Z ω (l, 4) := by
    intro ω h
    rw [w0, w4] at h
    exact uv (neg_injective (add_left_cancel h))
  have e24 : ∀ ω : Om G k, ww e f s Z ω (l, 2) ≠ ww e f s Z ω (l, 4) := by
    intro ω h
    rw [w2, w4] at h
    have h := add_left_cancel h
    refine xy (sub_eq_zero.1 ?_)
    have q : xx e s l - yy f s l = (aa e l - dd f l - uu e s l) + vv f s l := by rw [a, d]; abel
    rw [q, h, neg_add_cancel]
  have o := (oth_ne (H.s2 l)).1
  have lamcase : ∀ (ev : Om G k → Prop) [DecidablePred ev], (∀ ω, ev ω → lam e f s Z ω l = aa e l) →
      (univ.filter ev).card * Fintype.card G ≤ Fintype.card (Om G k) := fun ev _ h => ev_lam Z l _ h
  fin_cases t <;> fin_cases t' <;> first
    | exact ev_false fun ω h => h.2 rfl
    | exact ev_false fun ω h => o (by simpa [NN, side, sg] using (Prod.mk.inj h.1).1)
    | exact ev_false fun ω h => o (by simpa [NN, side, sg] using (Prod.mk.inj h.1).1.symm)
    | exact ev_false fun ω h => e02 ω (Prod.mk.inj h.1).2
    | exact ev_false fun ω h => e02 ω (Prod.mk.inj h.1).2.symm
    | exact ev_false fun ω h => e04 ω (Prod.mk.inj h.1).2
    | exact ev_false fun ω h => e04 ω (Prod.mk.inj h.1).2.symm
    | exact ev_false fun ω h => e24 ω (Prod.mk.inj h.1).2
    | exact ev_false fun ω h => e24 ω (Prod.mk.inj h.1).2.symm
    | exact lamcase _ fun ω h => odd ω (Prod.mk.inj h.1).2
    | exact lamcase _ fun ω h => odd ω (Prod.mk.inj h.1).2.symm

theorem bad_given (p : Fin k × Fin 5) (r : Fin k × Fin 4) :
    (univ.filter fun ω => NN e f s Z ω p = FF e f s r).card * Fintype.card G ≤ Fintype.card (Om G k) :=
  ev_ww Z p (fun _ => (FF e f s r).2) (fun _ _ => rfl) fun _ h => congrArg Prod.snd h

theorem bad_col (H : Hyps e f s) (q q' : Fin k × Fin 4) :
    (univ.filter fun ω => CC e f s Z ω q = CC e f s Z ω q' ∧ q ≠ q').card * Fintype.card G ≤
      Fintype.card (Om G k) := by
  have withf : ∀ (l : Fin k) (q' : Fin k × Fin 4), (l, (3 : Fin 4)) ≠ q' → ∀ (ev : Om G k → Prop) [DecidablePred ev],
      (∀ ω, ev ω → ff ω l = CC e f s Z ω q') → (univ.filter ev).card * Fintype.card G ≤ Fintype.card (Om G k) := by
    intro l q' ne ev _ h
    refine single_le ev (.inr l) (fun ω => CC e f s Z ω q') (fun ω z => ?_) h
    have la : ∀ m, lam e f s Z (Function.update ω (.inr l) z) m = lam e f s Z ω m := by
      intro m
      unfold lam
      rw [Function.update_of_ne (by simp)]
    obtain ⟨m, c⟩ := q'
    fin_cases c
    · rfl
    · rfl
    · exact la m
    · exact ff_inr ω l m (fun h => ne (by rw [h]; rfl)) z
  obtain ⟨l, c⟩ := q
  obtain ⟨l', c'⟩ := q'
  by_cases h3 : c = 3
  · subst h3
    by_cases ne : (l, (3 : Fin 4)) = (l', c')
    · exact ev_false fun ω h => h.2 ne
    · exact withf l (l', c') ne _ fun ω h => h.1
  by_cases h3' : c' = 3
  · subst h3'
    by_cases ne : (l', (3 : Fin 4)) = (l, c)
    · exact ev_false fun ω h => h.2 ne.symm
    · exact withf l' (l, c) ne _ fun ω h => h.1.symm
  have adl : ∀ m m' : Fin k, aa e m ≠ dd f m' := fun m m' => ne_ef H 2 m m'
  fin_cases c <;> fin_cases c' <;> first
    | exact absurd rfl h3
    | exact absurd rfl h3'
    | exact ev_false fun ω h => h.2 (by
        have q := inj_e H 2 (show nam (e l) 2 = nam (e l') 2 from h.1); rw [q])
    | exact ev_false fun ω h => h.2 (by
        have q := inj_f H 2 (show nam (f l) 2 = nam (f l') 2 from h.1); rw [q])
    | exact ev_false fun ω h => adl l l' h.1
    | exact ev_false fun ω h => adl l' l h.1.symm
    | exact ev_lam Z l (aa e l') fun ω h => h.1
    | exact ev_lam Z l (dd f l') fun ω h => h.1
    | exact ev_lam Z l' (aa e l) fun ω h => h.1.symm
    | exact ev_lam Z l' (dd f l) fun ω h => h.1.symm
    | skip
  -- two values of lambda
  by_cases ll : l = l'
  · exact ev_false fun ω h => h.2 (by rw [ll])
  by_cases rr : Z.rep l = Z.rep l'
  · refine ev_false fun ω h => ll (Z.inj l (mem_univ _) l' (mem_univ _) rr ?_)
    have a : ω (.inl (Z.rep l)) - Z.off l = ω (.inl (Z.rep l')) - Z.off l' := h.1
    rw [rr] at a
    exact sub_right_injective a
  refine single_le _ (.inl (Z.rep l)) (fun ω => ω (.inl (Z.rep l')) - Z.off l' + Z.off l) (fun ω z => ?_)
    fun ω h => ?_
  · show Function.update ω (.inl (Z.rep l)) z (.inl (Z.rep l')) - _ + _ = _
    rw [Function.update_of_ne (by simpa using Ne.symm rr)]
  · have a : ω (.inl (Z.rep l)) - Z.off l = ω (.inl (Z.rep l')) - Z.off l' := h.1
    rw [← a]; abel

theorem bad_le (H : Hyps e f s) :
    (univ.filter fun ω => ¬Good e f s Z ω).card * Fintype.card G ≤ 61 * k ^ 2 * Fintype.card (Om G k) := by
  set I := ((Fin k × Fin 5) × (Fin k × Fin 5)) ⊕ ((Fin k × Fin 5) × (Fin k × Fin 4)) ⊕
    ((Fin k × Fin 4) × (Fin k × Fin 4)) with hI
  set E : I → Finset (Om G k) := Sum.elim
    (fun p => univ.filter fun ω => NN e f s Z ω p.1 = NN e f s Z ω p.2 ∧ p.1 ≠ p.2)
    (Sum.elim (fun p => univ.filter fun ω => NN e f s Z ω p.1 = FF e f s p.2)
      (fun p => univ.filter fun ω => CC e f s Z ω p.1 = CC e f s Z ω p.2 ∧ p.1 ≠ p.2)) with hE
  have h := union_le (univ.filter fun ω => ¬Good e f s Z ω) E (Fintype.card G) (Fintype.card (Om G k))
    (fun ω hω => ?_) (fun i => ?_)
  · have c : Fintype.card I = 61 * k ^ 2 := by
      simp only [hI, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    rwa [c] at h
  · have bad := (mem_filter.1 hω).2
    rw [mem_biUnion]
    by_contra none
    apply bad
    have no : ∀ i, ω ∉ E i := fun i hi => none ⟨i, mem_univ _, hi⟩
    refine ⟨fun p p' q => ?_, fun p r q => ?_, fun p p' q => ?_⟩
    · by_contra ne
      exact no (.inl (p, p')) (mem_filter.2 ⟨mem_univ _, q, ne⟩)
    · exact no (.inr (.inl (p, r))) (mem_filter.2 ⟨mem_univ _, q⟩)
    · by_contra ne
      exact no (.inr (.inr (p, p'))) (mem_filter.2 ⟨mem_univ _, q, ne⟩)
  · rcases i with p | p | p
    · exact bad_inner Z H p.1 p.2
    · exact bad_given Z p.1 p.2
    · exact bad_col Z H p.1 p.2

/-! ## The events of the output -/

theorem mem_cells (ω : Om G k) (c : G × G)
    (h : c ∈ OO (e := e) (f := f) (s := s) Z ω ∪ II (e := e) (f := f) (s := s) Z ω) :
    ∃ l j, cell (e := e) (f := f) (s := s) Z ω l j = c := by
  rcases mem_union.1 h with h | h <;> obtain ⟨p, -, q⟩ := mem_image.1 h <;> exact ⟨_, _, q⟩

theorem name_event (H : Hyps e f s) (v : (abModel G).Nam) (hv : ¬Imposed (abModel G) e f s v) (ω : Om G k)
    (l : Fin k) (j : Fin 6) (h : nam (cell (e := e) (f := f) (s := s) Z ω l j) v.1 = v.2) :
    (∃ t, NN e f s Z ω (l, t) = v) ∨ (v.1 = 2 ∧ (ff ω l = v.2 ∨ lam e f s Z ω l = v.2 ∨
      lam e f s Z ω (Z.nxt l) = v.2)) := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := cell_names Z H ω l
  have h2 := H.s2 l
  have o := oth_ne h2
  have imp : ∀ κ : Fin 3, κ ≠ s l → v.1 = κ → (nam (e l) κ = v.2 ∨ nam (f l) κ = v.2) → False :=
    fun κ ne q w => hv ⟨l, q ▸ ne, q ▸ w⟩
  by_cases two : v.1 = 2
  · rw [two] at h
    have col : ff ω l = v.2 ∨ lam e f s Z ω l = v.2 ∨ lam e f s Z ω (Z.nxt l) = v.2 := by
      have ne2 : (2 : Fin 3) ≠ s l := Ne.symm h2
      fin_cases j <;> simp [cell, nam_two] at h
      · exact Or.inl (c0 ▸ h)
      · exact (imp 2 ne2 two (Or.inr (by rw [← h, c1]; rfl))).elim
      · exact (imp 2 ne2 two (Or.inl (by rw [← h, c2]; rfl))).elim
      · exact Or.inr (Or.inl (c3 ▸ h))
      · exact Or.inr (Or.inr (c4 ▸ h))
      · exact Or.inl (c5 ▸ h)
    exact Or.inr ⟨two, col⟩
  left
  have inner : ∀ t : Fin 5, v.1 = side s (l, t) → ww e f s Z ω (l, t) = v.2 → ∃ t, NN e f s Z ω (l, t) = v :=
    fun t a b => ⟨t, Prod.ext a.symm b⟩
  rcases kinds h2 two with q | q
  · rw [q] at h
    fin_cases j <;> simp [cell, nam_s h2] at h
    · exact inner 0 (by simp [side, sg, q]) h
    · exact inner 0 (by simp [side, sg, q]) h
    · exact inner 2 (by simp [side, sg, q]) h
    · exact inner 2 (by simp [side, sg, q]) h
    · exact inner 4 (by simp [side, sg, q]) h
    · exact inner 4 (by simp [side, sg, q]) h
  · rw [q] at h
    fin_cases j <;> simp [cell, nam_o h2] at h
    · exact (imp _ o.1 q (Or.inl h)).elim
    · exact inner 1 (by simp [side, sg, q]) h
    · exact inner 1 (by simp [side, sg, q]) h
    · exact inner 3 (by simp [side, sg, q]) h
    · exact inner 3 (by simp [side, sg, q]) h
    · exact (imp _ o.1 q (Or.inr h)).elim

theorem name_le (H : Hyps e f s) (v : (abModel G).Nam) (hv : ¬Imposed (abModel G) e f s v) :
    (univ.filter fun ω : Om G k => (abModel G).deg
      (OO (e := e) (f := f) (s := s) Z ω ∪ II (e := e) (f := f) (s := s) Z ω) v ≠ 0).card * Fintype.card G ≤
      8 * k * Fintype.card (Om G k) := by
  set I := Fin k × (Fin 5 ⊕ Fin 3) with hI
  set E : I → Finset (Om G k) := fun p => Sum.elim
    (fun t => univ.filter fun ω => NN e f s Z ω (p.1, t) = v)
    (fun c => univ.filter fun ω => ![ff ω p.1, lam e f s Z ω p.1, lam e f s Z ω (Z.nxt p.1)] c = v.2) p.2 with hE
  have h := union_le (univ.filter fun ω : Om G k => (abModel G).deg
      (OO (e := e) (f := f) (s := s) Z ω ∪ II (e := e) (f := f) (s := s) Z ω) v ≠ 0) E (Fintype.card G)
      (Fintype.card (Om G k)) (fun ω hω => ?_) (fun i => ?_)
  · have c : Fintype.card I = 8 * k := by
      simp only [hI, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; ring
    rwa [c] at h
  · have nz := (mem_filter.1 hω).2
    obtain ⟨c, hc⟩ := card_pos.1 (Nat.pos_of_ne_zero nz)
    obtain ⟨cm, cv⟩ := mem_filter.1 hc
    obtain ⟨l, j, q⟩ := mem_cells Z ω c cm
    subst q
    rw [mem_biUnion]
    rcases name_event Z H v hv ω l j cv with ⟨t, a⟩ | ⟨-, a | a | a⟩
    · exact ⟨(l, .inl t), mem_univ _, mem_filter.2 ⟨mem_univ _, a⟩⟩
    · exact ⟨(l, .inr 0), mem_univ _, mem_filter.2 ⟨mem_univ _, a⟩⟩
    · exact ⟨(l, .inr 1), mem_univ _, mem_filter.2 ⟨mem_univ _, a⟩⟩
    · exact ⟨(l, .inr 2), mem_univ _, mem_filter.2 ⟨mem_univ _, a⟩⟩
  · obtain ⟨l, t | c⟩ := i
    · simp only [hE, Sum.elim_inl]
      refine ev_ww Z (l, t) (fun _ => v.2) (fun _ _ => rfl) fun ω q => ?_
      exact congrArg Prod.snd q
    · simp only [hE, Sum.elim_inr]
      fin_cases c
      · refine ev_ff l v.2 fun ω q => ?_
        simpa using q
      · refine ev_lam Z l v.2 fun ω q => ?_
        simpa using q
      · refine ev_lam Z (Z.nxt l) v.2 fun ω q => ?_
        simpa using q

theorem cell_vertex (H : Hyps e f s) (ω : Om G k) (l : Fin k) (j : Fin 6) :
    nam (cell (e := e) (f := f) (s := s) Z ω l j) (s l) = ww e f s Z ω (l, ![0, 0, 2, 2, 4, 4] j) := by
  fin_cases j <;> simp [cell, nam_s (H.s2 l)]

theorem cell_le (H : Hyps e f s) (c : G × G) :
    (univ.filter fun ω : Om G k => c ∈ OO (e := e) (f := f) (s := s) Z ω ∪ II (e := e) (f := f) (s := s) Z ω).card *
      Fintype.card G ≤ 6 * k * Fintype.card (Om G k) := by
  set E : Fin k × Fin 6 → Finset (Om G k) := fun p =>
    univ.filter fun ω => cell (e := e) (f := f) (s := s) Z ω p.1 p.2 = c with hE
  have h := union_le (univ.filter fun ω : Om G k =>
      c ∈ OO (e := e) (f := f) (s := s) Z ω ∪ II (e := e) (f := f) (s := s) Z ω) E (Fintype.card G)
      (Fintype.card (Om G k)) (fun ω hω => ?_) (fun p => ?_)
  · have q : Fintype.card (Fin k × Fin 6) = 6 * k := by
      simp only [Fintype.card_prod, Fintype.card_fin]; ring
    rwa [q] at h
  · obtain ⟨l, j, q⟩ := mem_cells Z ω c (mem_filter.1 hω).2
    exact mem_biUnion.2 ⟨(l, j), mem_univ _, mem_filter.2 ⟨mem_univ _, q⟩⟩
  · refine ev_ww Z (p.1, ![0, 0, 2, 2, 4, 4] p.2) (fun _ => nam c (s p.1)) (fun _ _ => rfl) fun ω q => ?_
    rw [← cell_vertex Z H, q]

theorem cell_le2 (H : Hyps e f s) (c : G × G) (free : ∀ κ, ¬Imposed (abModel G) e f s (κ, (abModel G).na c κ)) :
    (univ.filter fun ω : Om G k => c ∈ OO (e := e) (f := f) (s := s) Z ω ∪ II (e := e) (f := f) (s := s) Z ω).card *
      Fintype.card G ^ 2 ≤ 2 * k * Fintype.card (Om G k) := by
  set E : Fin k × Fin 2 → Finset (Om G k) := fun p =>
    univ.filter fun ω => cell (e := e) (f := f) (s := s) Z ω p.1 (![3, 4] p.2) = c with hE
  have h := union_le (univ.filter fun ω : Om G k =>
      c ∈ OO (e := e) (f := f) (s := s) Z ω ∪ II (e := e) (f := f) (s := s) Z ω) E (Fintype.card G ^ 2)
      (Fintype.card (Om G k)) (fun ω hω => ?_) (fun p => ?_)
  · have q : Fintype.card (Fin k × Fin 2) = 2 * k := by
      simp only [Fintype.card_prod, Fintype.card_fin]; ring
    rwa [q] at h
  · obtain ⟨l, j, q⟩ := mem_cells Z ω c (mem_filter.1 hω).2
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := cell_names Z H ω l
    have h2 := H.s2 l
    have o := oth_ne h2
    have imp : ∀ κ : Fin 3, κ ≠ s l → (nam (e l) κ = nam c κ ∨ nam (f l) κ = nam c κ) → False :=
      fun κ ne w => free κ ⟨l, ne, w⟩
    have ne2 : (2 : Fin 3) ≠ s l := Ne.symm h2
    have col : nam (cell (e := e) (f := f) (s := s) Z ω l j) 2 = nam c 2 := by rw [q]
    have ot : nam (cell (e := e) (f := f) (s := s) Z ω l j) (oth (s l)) = nam c (oth (s l)) := by rw [q]
    have j34 : j = 3 ∨ j = 4 := by
      fin_cases j
      · refine (imp _ o.1 (Or.inl ?_)).elim
        rw [← ot]; simp [cell, nam_o h2, uu]
      · refine (imp 2 ne2 (Or.inr ?_)).elim
        rw [← col]; simp [cell, nam_two, c1, dd]
      · refine (imp 2 ne2 (Or.inl ?_)).elim
        rw [← col]; simp [cell, nam_two, c2, aa]
      · exact Or.inl rfl
      · exact Or.inr rfl
      · refine (imp _ o.1 (Or.inr ?_)).elim
        rw [← ot]; simp [cell, nam_o h2, vv]
    rw [mem_biUnion]
    rcases j34 with rfl | rfl
    · exact ⟨(l, 0), mem_univ _, mem_filter.2 ⟨mem_univ _, q⟩⟩
    · exact ⟨(l, 1), mem_univ _, mem_filter.2 ⟨mem_univ _, q⟩⟩
  · obtain ⟨l, m⟩ := p
    obtain h2 := H.s2 l
    fin_cases m
    · refine ev_two Z l l (nam c 2) (nam c (s l) - (aa e l - dd f l - uu e s l)) fun ω q => ?_
      have q : cell (e := e) (f := f) (s := s) Z ω l 3 = c := q
      constructor
      · rw [← q, ← (cell_names Z H ω l).2.2.2.1]
        simp [cell, nam_two]
      · have v := cell_vertex Z H ω l 3
        rw [q] at v
        have w : ww e f s Z ω (l, 2) = ff ω l + (aa e l - dd f l - uu e s l) := by simp [ww, sg, RR]
        have v' : nam c (s l) = ww e f s Z ω (l, 2) := v
        rw [v', w]; abel
    · refine ev_two Z (Z.nxt l) l (nam c 2) (nam c (s l) + vv f s l) fun ω q => ?_
      have q : cell (e := e) (f := f) (s := s) Z ω l 4 = c := q
      constructor
      · rw [← q, ← (cell_names Z H ω l).2.2.2.2.1]
        simp [cell, nam_two]
      · have v := cell_vertex Z H ω l 4
        rw [q] at v
        have w : ww e f s Z ω (l, 4) = ff ω l + -vv f s l := by simp [ww, sg, RR]
        have v' : nam c (s l) = ww e f s Z ω (l, 4) := v
        rw [v', w]; abel

end Probability

/-! ## The theorem -/

theorem pathsAbelian : PathsAbelian := by
  intro Ck
  have t : Filter.Tendsto (fun n : ℕ => Real.log n ^ 2 / (n : ℝ)) Filter.atTop (nhds 0) := by
    have a := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, one_mul, add_zero] using a
  have small := t.eventually_lt_const (show (0 : ℝ) < 1 / (122 * Ck ^ 2 + 1) by positivity)
  obtain ⟨n1, h1⟩ := Filter.eventually_atTop.1 (small.and (Filter.eventually_ge_atTop 3))
  refine ⟨16 * |Ck|, n1, fun G _ _ _ hG k e f s hk hs inj sum => ?_⟩
  set n := Fintype.card G with hn
  have nM : (abModel G).n = n := rfl
  obtain ⟨sm, n3⟩ := h1 n hG
  have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have L1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le n0]
    have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact this.trans (by exact_mod_cast n3)
  rw [nM] at hk
  have kC : (k : ℝ) ≤ |Ck| * Real.log n := hk.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have k2 : (122 : ℝ) * (k : ℝ) ^ 2 ≤ n := by
    have a : (k : ℝ) ^ 2 ≤ (|Ck| * Real.log n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) kC 2
    rw [mul_pow, sq_abs] at a
    rw [div_lt_div_iff₀ n0 (by positivity), one_mul] at sm
    have q : 0 ≤ Real.log n ^ 2 := sq_nonneg _
    nlinarith
  have H : Hyps e f s := ⟨hs, inj, sum⟩
  obtain ⟨Z⟩ := cyc_all (zz e f s) univ H.sum
  set GS := univ.filter (fun ω : Om G k => Good e f s Z ω) with hGS
  set out : Om G k → Finset (abModel G).Cell × Finset (abModel G).Cell := fun ω =>
    (OO (e := e) (f := f) (s := s) Z ω, II (e := e) (f := f) (s := s) Z ω) with hout
  set N := Fintype.card (Om G k) with hN
  have N0 : (0 : ℝ) < N := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Om G k))
  have half : (N : ℝ) ≤ 2 * GS.card := by
    have b := bad_le Z H
    have b' : ((univ.filter fun ω : Om G k => ¬Good e f s Z ω).card : ℝ) * n ≤ 61 * (k : ℝ) ^ 2 * N := by
      exact_mod_cast b
    have c := card_filter_add_card_filter_not (s := (univ : Finset (Om G k))) (fun ω => Good e f s Z ω)
    rw [card_univ, ← hGS, ← hN] at c
    have c' : (GS.card : ℝ) + (univ.filter fun ω : Om G k => ¬Good e f s Z ω).card = N := by exact_mod_cast c
    have d : ((univ.filter fun ω : Om G k => ¬Good e f s Z ω).card : ℝ) * n ≤ (N : ℝ) / 2 * n := by
      refine b'.trans ?_
      have := mul_le_mul_of_nonneg_right k2 N0.le
      linarith
    have := le_of_mul_le_mul_right d n0
    linarith
  have GS0 : (0 : ℝ) < GS.card := by linarith
  set μ : Finset (abModel G).Cell × Finset (abModel G).Cell → ℝ := fun o =>
    ((GS.filter fun ω => out ω = o).card : ℝ) / GS.card with hμ
  have prob : ∀ (P : Finset (abModel G).Cell × Finset (abModel G).Cell → Prop) [DecidablePred P] (m B : ℕ),
      (univ.filter fun ω => P (out ω)).card * n ^ m ≤ B * N →
      ∑ o ∈ univ.filter P, μ o ≤ 2 * (B : ℝ) / (n : ℝ) ^ m := by
    intro P _ m B h
    have s : ∑ o ∈ univ.filter P, μ o = ((GS.filter fun ω => out ω ∈ univ.filter P).card : ℝ) / GS.card := by
      simp only [hμ]
      rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    have le : (GS.filter fun ω => out ω ∈ univ.filter P).card ≤ (univ.filter fun ω => P (out ω)).card :=
      card_le_card fun ω hω => mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hω).2).2⟩
    have h' : ((univ.filter fun ω => P (out ω)).card : ℝ) * (n : ℝ) ^ m ≤ B * N := by exact_mod_cast h
    rw [s, div_le_div_iff₀ GS0 (by positivity)]
    have a := mul_le_mul_of_nonneg_right (show ((GS.filter fun ω => out ω ∈ univ.filter P).card : ℝ) ≤
      (univ.filter fun ω => P (out ω)).card by exact_mod_cast le) (show (0 : ℝ) ≤ (n : ℝ) ^ m by positivity)
    have b := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) B)
    linarith
  have Ck0 := abs_nonneg Ck
  have big : ∀ c : ℝ, c ≤ 16 → c * k ≤ 16 * |Ck| * Real.log n ^ 2 := by
    intro c hc
    have a : (k : ℝ) ≤ |Ck| * Real.log n ^ 2 :=
      kC.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ L1 two_ne_zero) Ck0)
    have := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) k)
    have e : 16 * |Ck| * Real.log n ^ 2 = 16 * (|Ck| * Real.log n ^ 2) := by ring
    rw [e]
    linarith
  refine ⟨μ, fun o => by positivity, ?_, fun o ho => ?_, fun v hv => ?_, fun c => ?_, fun c free => ?_⟩
  · simp only [hμ]
    rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
    have : GS.filter (fun ω => out ω ∈ univ) = GS := filter_true_of_mem fun _ _ => mem_univ _
    rw [this, div_self GS0.ne']
  · have ne : (GS.filter fun ω => out ω = o).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro q
      apply ho
      simp only [hμ, q, card_empty, Nat.cast_zero, zero_div]
    obtain ⟨ω, hω⟩ := ne
    obtain ⟨g, q⟩ := mem_filter.1 hω
    have good := (mem_filter.1 g).2
    subst q
    refine ⟨realises Z H good, ?_⟩
    have a : (OO (e := e) (f := f) (s := s) Z ω).card ≤ 3 * k :=
      card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm])
    have b : (II (e := e) (f := f) (s := s) Z ω).card ≤ 3 * k :=
      card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm])
    have c : ((out ω).1 ∪ (out ω).2).card ≤ 6 * k :=
      (card_union_le _ _).trans (by simp only [hout]; omega)
    rw [nM]
    refine le_trans ?_ (big 6 (by norm_num))
    exact_mod_cast c
  · have h := name_le Z H v hv
    have := prob (fun o => (abModel G).deg (o.1 ∪ o.2) v ≠ 0) 1 (8 * k) (by rw [pow_one]; exact h)
    rw [pow_one] at this
    rw [nM]
    refine this.trans (div_le_div_of_nonneg_right ?_ n0.le)
    push_cast
    have := big 16 le_rfl
    linarith
  · have h := cell_le (e := e) (f := f) (s := s) Z H c
    have := prob (fun o => c ∈ o.1 ∪ o.2) 1 (6 * k) (by rw [pow_one]; exact h)
    rw [pow_one] at this
    rw [nM]
    refine this.trans (div_le_div_of_nonneg_right ?_ n0.le)
    push_cast
    have := big 12 (by norm_num)
    linarith
  · have h := cell_le2 (e := e) (f := f) (s := s) Z H c free
    have := prob (fun o => c ∈ o.1 ∪ o.2) 2 (2 * k) h
    rw [nM]
    refine this.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    push_cast
    have := big 4 (by norm_num)
    linarith

end Groups.PathsProof
