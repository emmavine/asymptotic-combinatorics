module

public import Spectrum.Small.Lemmas2

/-!
# Squares in which almost all pairs are Hamiltonian: lemma `even`
-/

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ} {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

/-- All pairs of symbols of `H` are Hamiltonian, and at most `μ` symbols are not in `H`. -/
structure Almost (F : Fin n → Perm (Fin n)) (H : Finset (Fin n)) (μ : ℕ) : Prop where
  ham : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → Ham F u v
  few : Hᶜ.card ≤ μ

/-- The symbol `b` of the data `(t, a, x)`. -/
def bsym (J : Fin n → Fin n → Fin n) (F : Fin n → Perm (Fin n)) (t a x : Fin n) : Fin n :=
  J (Pm F t a (Pm F t a x)) (F t x)

/-- The symbol `c` of the data `(t, a, x)`. -/
def csym (J : Fin n → Fin n → Fin n) (F : Fin n → Perm (Fin n)) (t a x : Fin n) : Fin n :=
  J x (F t (Pm F t a (Pm F t a x)))

theorem exists_data' (Sq : Square J F) (n4 : 4 ≤ n) {t a : Fin n} (ta : t ≠ a) (H : Ham F t a) (x : Fin n) :
    Data J F t a x (Pm F t a x) (Pm F t a (Pm F t a x)) (bsym J F t a x) (csym J F t a x) := by
  obtain ⟨b, c, D⟩ := exists_data Sq n4 ta H x
  have eb : bsym J F t a x = b := by
    unfold bsym; exact (sym_iff Sq _ _ _).2 D.b_def.symm
  have ec : csym J F t a x = c := by
    unfold csym; exact (sym_iff Sq _ _ _).2 D.c_def.symm
  rw [eb, ec]; exact D

theorem card_filter_prod3 (P : Fin n → Fin n → Fin n → Prop) [∀ t a x, Decidable (P t a x)] (i : ℕ)
    (h : ∀ a x, (univ.filter fun t => P t a x).card ≤ i) :
    (univ.filter fun q : Fin n × Fin n × Fin n => P q.1 q.2.1 q.2.2).card ≤ i * n ^ 2 := by
  have e : (univ.filter fun q : Fin n × Fin n × Fin n => P q.1 q.2.1 q.2.2).card =
      ∑ w : Fin n × Fin n, (univ.filter fun t => P t w.1 w.2).card := by
    simp only [card_filter]
    rw [Fintype.sum_prod_type_right]
  rw [e]
  refine (sum_le_sum fun w _ => h w.1 w.2).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, sq, mul_comm]

/-- `c` determines `t`. -/
theorem csym_count (Sq : Square J F) (H : Finset (Fin n)) (a x : Fin n) :
    (univ.filter fun t => csym J F t a x ∉ H).card ≤ Hᶜ.card := by
  refine card_le_card_of_injOn (fun t => csym J F t a x)
    (fun t ht => mem_coe.2 (mem_compl.2 (mem_filter.1 (mem_coe.1 ht)).2)) fun t _ t' _ e => ?_
  have v : ∀ t, csym J F t a x = J x (F a (Pm F t a x)) := fun t => by unfold csym; rw [Pm_spec]
  simp only [v] at e
  have h1 := Sq.latin.1 x
  have h2 : F a (Pm F t a x) = F a (Pm F t' a x) := by
    have q := (sym_iff Sq x _ _).1 e
    have q' := (sym_iff Sq x (F a (Pm F t' a x)) _).1 rfl
    rw [q, ← q']
  have h3 := (F a).injective h2
  have k : F t (Pm F t a x) = F t' (Pm F t a x) := by
    rw [Pm_spec]; conv_rhs => rw [h3]
    rw [Pm_spec]
  have s1 := Sq.cell t (Pm F t a x)
  rw [k, Sq.cell t'] at s1
  exact s1.symm

/-- `b` is outside `H` for at most half of the triples, up to `μ² n²`. -/
theorem bsym_count (Sq : Square J F) (H : Finset (Fin n)) :
    2 * (univ.filter fun q : Fin n × Fin n × Fin n => bsym J F q.1 q.2.1 q.2.2 ∉ H).card ≤
      n ^ 3 + Hᶜ.card ^ 2 * n ^ 2 := by
  set L : Fin n → Fin n → Finset (Fin n) := fun t v => Hᶜ.image fun g => Pm F t g v with hL
  have memL : ∀ t x v, J v (F t x) ∉ H ↔ x ∈ L t v := by
    intro t x v
    rw [hL, mem_image]
    constructor
    · intro h
      refine ⟨_, mem_compl.2 h, ?_⟩
      exact (F t).injective (by rw [Pm_spec]; exact ((sym_iff Sq _ _ _).1 rfl).symm)
    · rintro ⟨g, hg, e⟩
      have : F g v = F t x := by rw [← e, Pm_spec]
      rw [← this, Sq.cell]
      exact mem_compl.1 hg
  set P : Fin n → Fin n → Perm (Fin n) := fun t a => Pm F t a with hP
  have inv : ∀ t a, P a t = (P t a)⁻¹ := fun t a => by simp [hP, Pm, mul_inv_rev]
  -- the count for a fixed pair
  set B : Fin n → Fin n → ℕ := fun t a => (univ.filter fun v => ((P t a)⁻¹ ^ 2 : Perm (Fin n)) v ∈ L t v).card with hB
  set E1 : Fin n → Fin n → ℕ := fun t a => (univ.filter fun v => (P t a ^ 3 : Perm (Fin n)) v ∈ L t v).card with hE1
  set E2 : Fin n → Fin n → ℕ := fun t a =>
    (univ.filter fun v => P t a v ∈ L t ((P t a ^ 3 : Perm (Fin n)) v)).card with hE2
  have total : (univ.filter fun q : Fin n × Fin n × Fin n => bsym J F q.1 q.2.1 q.2.2 ∉ H).card =
      ∑ t, ∑ a, B t a := by
    have e : (univ.filter fun q : Fin n × Fin n × Fin n => bsym J F q.1 q.2.1 q.2.2 ∉ H).card =
        ∑ t, ∑ a, (univ.filter fun x => bsym J F t a x ∉ H).card := by
      simp only [card_filter]
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun t _ => by rw [Fintype.sum_prod_type]
    rw [e]
    refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => ?_
    refine card_equiv (P t a ^ 2) fun x => ?_
    simp only [mem_filter, mem_univ, true_and]
    have q : ((P t a)⁻¹ ^ 2 : Perm (Fin n)) ((P t a ^ 2 : Perm (Fin n)) x) = x := by
      rw [inv_pow, ← Perm.mul_apply, inv_mul_cancel]; rfl
    rw [q, ← memL]
    rfl
  have sym : ∀ t a, B a t = E1 t a := by
    intro t a
    refine congrArg card (filter_congr fun v _ => ?_)
    have La : ∀ w, w ∈ L a v ↔ P t a w ∈ L t v := by
      intro w
      simp only [hL, mem_image]
      refine exists_congr fun g => and_congr_right fun _ => ?_
      have e : P t a (Pm F a g v) = Pm F t g v :=
        (F t).injective (by rw [hP, Pm_spec, Pm_spec, Pm_spec])
      rw [← e]
      exact (P t a).injective.eq_iff.symm
    rw [La, inv t a, inv_inv, ← Perm.mul_apply, ← pow_succ']
  have shift : ∀ t a, B t a = E2 t a := by
    intro t a
    symm
    refine card_equiv (P t a ^ 3) fun v => ?_
    simp only [mem_filter, mem_univ, true_and]
    have q : ((P t a)⁻¹ ^ 2 : Perm (Fin n)) ((P t a ^ 3 : Perm (Fin n)) v) = P t a v := by
      rw [inv_pow, ← Perm.mul_apply, show P t a ^ 3 = P t a ^ 2 * P t a from pow_succ _ 2, inv_mul_cancel_left]
    rw [q]
  have both : ∀ t, ∑ a, (univ.filter fun v => (P t a ^ 3 : Perm (Fin n)) v ∈ L t v ∧
      P t a v ∈ L t ((P t a ^ 3 : Perm (Fin n)) v)).card ≤ n * Hᶜ.card ^ 2 := by
    intro t
    have e : ∑ a, (univ.filter fun v => (P t a ^ 3 : Perm (Fin n)) v ∈ L t v ∧
        P t a v ∈ L t ((P t a ^ 3 : Perm (Fin n)) v)).card = ∑ v, (univ.filter fun a =>
          (P t a ^ 3 : Perm (Fin n)) v ∈ L t v ∧ P t a v ∈ L t ((P t a ^ 3 : Perm (Fin n)) v)).card := by
      simp only [card_filter]; rw [sum_comm]
    rw [e]
    have each : ∀ v, (univ.filter fun a => (P t a ^ 3 : Perm (Fin n)) v ∈ L t v ∧
        P t a v ∈ L t ((P t a ^ 3 : Perm (Fin n)) v)).card ≤ Hᶜ.card ^ 2 := by
      intro v
      have inj : Function.Injective fun a => P t a v := by
        intro a a' h
        have h1 : F a v = F a' v := by
          have := congrArg (F t) h
          simpa only [hP, Pm_spec] using this
        have s1 := Sq.cell a v
        rw [h1, Sq.cell] at s1
        exact s1.symm
      have c : (univ.filter fun a => (P t a ^ 3 : Perm (Fin n)) v ∈ L t v ∧
          P t a v ∈ L t ((P t a ^ 3 : Perm (Fin n)) v)).card ≤ ((L t v).biUnion fun u => L t u).card := by
        refine card_le_card_of_injOn (fun a => P t a v) (fun a ha => ?_) inj.injOn
        obtain ⟨h1, h2⟩ := (mem_filter.1 (mem_coe.1 ha)).2
        exact mem_coe.2 (mem_biUnion.2 ⟨_, h1, h2⟩)
      refine c.trans ((card_biUnion_le_card_mul _ _ Hᶜ.card fun u _ => card_image_le).trans ?_)
      rw [sq]
      exact Nat.mul_le_mul_right _ card_image_le
    refine (sum_le_sum fun v _ => each v).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have pair : ∀ t a, E1 t a + E2 t a ≤ n + (univ.filter fun v => (P t a ^ 3 : Perm (Fin n)) v ∈ L t v ∧
      P t a v ∈ L t ((P t a ^ 3 : Perm (Fin n)) v)).card := by
    intro t a
    have u := card_union_add_card_inter (univ.filter fun v => (P t a ^ 3 : Perm (Fin n)) v ∈ L t v)
      (univ.filter fun v => P t a v ∈ L t ((P t a ^ 3 : Perm (Fin n)) v))
    rw [← filter_and] at u
    have le := card_le_univ ((univ.filter fun v => (P t a ^ 3 : Perm (Fin n)) v ∈ L t v) ∪
      (univ.filter fun v => P t a v ∈ L t ((P t a ^ 3 : Perm (Fin n)) v)))
    rw [Fintype.card_fin] at le
    simp only [hE1, hE2]
    omega
  have sumB : ∑ t, ∑ a, B t a = ∑ t, ∑ a, E1 t a := by
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun a _ => sym t a
  have sumB' : ∑ t, ∑ a, B t a = ∑ t, ∑ a, E2 t a :=
    sum_congr rfl fun t _ => sum_congr rfl fun a _ => shift t a
  rw [total, two_mul]
  conv_lhs => arg 1; rw [sumB]
  conv_lhs => arg 2; rw [sumB']
  rw [← sum_add_distrib]
  have h : ∀ t, ∑ a, E1 t a + ∑ a, E2 t a ≤ n ^ 2 + n * Hᶜ.card ^ 2 := by
    intro t
    rw [← sum_add_distrib]
    refine (sum_le_sum fun a _ => pair t a).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sq]
    exact Nat.add_le_add_left (both t) _
  refine (sum_le_sum fun t _ => h t).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- There is a triple `(t, a, x)` with `t ≠ a`, and `t, a, b, c` in `H`. -/
theorem good_triple (Sq : Square J F) (H : Finset (Fin n)) {μ : ℕ} (few : Hᶜ.card ≤ μ)
    (big : μ ^ 2 + 6 * μ + 2 < n) : ∃ t a x : Fin n, t ≠ a ∧ t ∈ H ∧ a ∈ H ∧ bsym J F t a x ∈ H ∧
      csym J F t a x ∈ H := by
  by_contra no
  push Not at no
  set T : Fin n × Fin n × Fin n → Prop := fun _ => True
  have cover : (univ : Finset (Fin n × Fin n × Fin n)) ⊆
      (((univ.filter fun q : Fin n × Fin n × Fin n => q.1 ∈ Hᶜ) ∪
        univ.filter fun q : Fin n × Fin n × Fin n => q.2.1 ∈ Hᶜ) ∪
        univ.filter fun q : Fin n × Fin n × Fin n => q.1 = q.2.1) ∪
      ((univ.filter fun q : Fin n × Fin n × Fin n => csym J F q.1 q.2.1 q.2.2 ∉ H) ∪
        univ.filter fun q : Fin n × Fin n × Fin n => bsym J F q.1 q.2.1 q.2.2 ∉ H) := by
    rintro ⟨t, a, x⟩ -
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_compl]
    by_cases h1 : t ∈ H
    swap
    · exact Or.inl (Or.inl (Or.inl h1))
    by_cases h2 : a ∈ H
    swap
    · exact Or.inl (Or.inl (Or.inr h2))
    by_cases h3 : t = a
    · exact Or.inl (Or.inr h3)
    by_cases h4 : bsym J F t a x ∈ H
    · exact Or.inr (Or.inl (no t a x h3 h1 h2 h4))
    · exact Or.inr (Or.inr h4)
  have c1 : (univ.filter fun q : Fin n × Fin n × Fin n => q.1 ∈ Hᶜ).card ≤ μ * n ^ 2 :=
    card_filter_prod3 (fun t _ _ => t ∈ Hᶜ) μ fun _ _ => by
      rw [filter_mem_eq_inter, univ_inter]; exact few
  have c2 : (univ.filter fun q : Fin n × Fin n × Fin n => q.2.1 ∈ Hᶜ).card ≤ μ * n ^ 2 := by
    have e : (univ.filter fun q : Fin n × Fin n × Fin n => q.2.1 ∈ Hᶜ) = univ ×ˢ (Hᶜ ×ˢ univ) := by
      ext ⟨t, a, x⟩
      rw [mem_filter, mem_product, mem_product]
      simp only [mem_univ, true_and, and_true]
    rw [e, card_product, card_product, card_univ, Fintype.card_fin]
    have := Nat.mul_le_mul_right n few
    have := Nat.mul_le_mul_left n this
    refine this.trans_eq (by ring)
  have c3 : (univ.filter fun q : Fin n × Fin n × Fin n => q.1 = q.2.1).card ≤ 1 * n ^ 2 :=
    card_filter_prod3 (fun t a _ => t = a) 1 fun a _ => by
      rw [filter_eq' univ a, if_pos (mem_univ _), card_singleton]
  have c4 : (univ.filter fun q : Fin n × Fin n × Fin n => csym J F q.1 q.2.1 q.2.2 ∉ H).card ≤ μ * n ^ 2 :=
    card_filter_prod3 (fun t a x => csym J F t a x ∉ H) μ fun a x => (csym_count Sq H a x).trans few
  have c5 := bsym_count (J := J) (F := F) Sq H
  have h := card_le_card cover
  have u1 := h.trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl)) (card_union_le _ _)))
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at u1
  have c5' : 2 * (univ.filter fun q : Fin n × Fin n × Fin n => bsym J F q.1 q.2.1 q.2.2 ∉ H).card ≤
      n ^ 3 + μ ^ 2 * n ^ 2 := c5.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left few 2)) _)
  have key : n * (n * n) ≤ 2 * (3 * μ + 1) * n ^ 2 + μ ^ 2 * n ^ 2 := by
    have e : n * (n * n) = n ^ 3 := by ring
    have e2 : 2 * (3 * μ + 1) * n ^ 2 = 2 * (μ * n ^ 2 + μ * n ^ 2 + 1 * n ^ 2 + μ * n ^ 2) := by ring
    omega
  have : (μ ^ 2 + 6 * μ + 2) * n ^ 2 < n * n ^ 2 := by
    have n0 : 0 < n ^ 2 := pow_pos (by omega) 2
    exact Nat.mul_lt_mul_of_pos_right big n0
  have e3 : (μ ^ 2 + 6 * μ + 2) * n ^ 2 = 2 * (3 * μ + 1) * n ^ 2 + μ ^ 2 * n ^ 2 := by ring
  have e4 : n * n ^ 2 = n * (n * n) := by ring
  omega

theorem exists_avoiding (S T : Finset (Fin n)) (h : T.card < S.card) : ∃ s ∈ S, s ∉ T := by
  by_contra c
  push Not at c
  exact absurd (card_le_card c) (not_le.2 h)

/-- Three further symbols of `H`. -/
theorem three_more {H T : Finset (Fin n)} (h : T.card + 3 ≤ H.card) : ∃ u ∈ H, ∃ v ∈ H, ∃ w ∈ H,
    u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ u ∉ T ∧ v ∉ T ∧ w ∉ T := by
  have c : 3 ≤ (H \ T).card := by
    have := le_card_sdiff T H
    omega
  obtain ⟨S, sub, cS⟩ := exists_subset_card_eq c
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := card_eq_three.1 cS
  have mu := mem_sdiff.1 (sub (mem_insert_self _ _))
  have mv := mem_sdiff.1 (sub (mem_insert_of_mem (mem_insert_self _ _)))
  have mw := mem_sdiff.1 (sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  exact ⟨u, mu.1, v, mv.1, w, mw.1, uv, uw, vw, mu.2, mv.2, mw.2⟩

/-- Three pairwise Hamiltonian symbols of `H` outside `T` realise `6`. -/
theorem six_avoiding (Sq : Square J F) (n2 : 2 ≤ n) {H T : Finset (Fin n)} {μ : ℕ} (A : Almost F H μ)
    (h : T.card + 3 ≤ H.card) : ∃ S : Finset (Fin n), S ⊆ H ∧ S.card ≤ 3 ∧ Disjoint S T ∧ Realises J F S 6 := by
  obtain ⟨u, uH, v, vH, w, wH, uv, uw, vw, uT, vT, wT⟩ := three_more h
  refine ⟨{u, v, w}, ?_, card_le_three, ?_, ham_three Sq n2 uv uw vw (A.ham u uH v vH uv) (A.ham u uH w wH uw)
    (A.ham v vH w wH vw)⟩
  · intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with h | h | h <;> rw [h] <;> assumption
  · refine disjoint_left.2 fun s hs hsT => ?_
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with h | h | h <;> rw [h] at hsT
    exacts [uT hsT, vT hsT, wT hsT]

/-- Lemma `even`: at most six symbols realise `6, 8, 10, 12`, also away from a small set `T`. -/
theorem even_values (Sq : Square J F) {H T : Finset (Fin n)} {μ ν : ℕ} (A : Almost F H μ) (Tν : T.card ≤ ν)
    (big : (μ + ν) ^ 2 + 6 * (μ + ν) + 10 < n) {e : ℕ} (he : e ∈ ({6, 8, 10, 12} : Finset ℕ)) :
    ∃ S : Finset (Fin n), S.card ≤ 6 ∧ Disjoint S T ∧ Realises J F S e := by
  have n4 : 4 ≤ n := by omega
  have n0 : 0 < n := by omega
  set H' := H \ T with hH'
  have A' : Almost F H' (μ + ν) := by
    refine ⟨fun u hu v hv => A.ham u (mem_sdiff.1 hu).1 v (mem_sdiff.1 hv).1, ?_⟩
    have c : H'ᶜ ⊆ Hᶜ ∪ T := by
      intro w hw
      rw [mem_union, mem_compl]
      by_cases q : w ∈ H
      · exact Or.inr (by_contra fun r => mem_compl.1 hw (mem_sdiff.2 ⟨q, r⟩))
      · exact Or.inl q
    exact (card_le_card c).trans ((card_union_le _ _).trans (Nat.add_le_add A.few Tν))
  have cH : n ≤ H'.card + (μ + ν) := by
    have := card_add_card_compl H'
    rw [Fintype.card_fin] at this
    have := A'.few
    omega
  have dT : ∀ S : Finset (Fin n), S ⊆ H' → Disjoint S T := fun S s =>
    disjoint_left.2 fun w hw => (mem_sdiff.1 (s hw)).2
  have sq : 0 ≤ (μ + ν) ^ 2 := Nat.zero_le _
  have H9 : 9 ≤ H'.card := by omega
  simp only [mem_insert, mem_singleton] at he
  have six : ∃ S : Finset (Fin n), S ⊆ H' ∧ S.card ≤ 3 ∧ Disjoint S ∅ ∧ Realises J F S 6 :=
    six_avoiding Sq (by omega) A' (T := ∅) (by rw [card_empty]; omega)
  have main : ∃ S : Finset (Fin n), S ⊆ H' ∧ S.card ≤ 6 ∧ Realises J F S 8 ∧ Realises J F S 10 := by
    obtain ⟨t, a, x, ta, tH, aH, bH, cH'⟩ := good_triple (J := J) (F := F) Sq H' A'.few (by omega)
    have D := exists_data' Sq n4 ta (A'.ham t tH a aH ta) x
    generalize bsym J F t a x = b at D bH
    generalize csym J F t a x = c at D cH'
    generalize Pm F t a (Pm F t a x) = z at D
    generalize Pm F t a x = y at D
    have Htc := A'.ham t tH c cH' D.ct.symm
    obtain ⟨G, G', fz, fz', -, six', e2, -, G'a, G'o⟩ := two Sq D n4 Htc
    have s6 := six' (A'.ham t tH b bH D.bt.symm) (A'.ham b bH c cH' (bc_ne Sq D n4 Htc))
    obtain ⟨f, fH, fT⟩ := exists_avoiding H' {t, a, b, c} (lt_of_le_of_lt card_le_four (by omega))
    simp only [mem_insert, mem_singleton, not_or] at fT
    obtain ⟨ft, fa, fb, fc⟩ := fT
    set U : Finset (Fin n) := {t, a, b, c, f} with hU
    have sub : ({t, a, b, c} : Finset (Fin n)) ⊆ U := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with h | h | h | h <;> simp [hU, h]
    have Gf : G' f = F f := G'o f (by simp [ft, fa, fb, fc])
    obtain ⟨G'', fz'', e3⟩ := two_more Sq D n4 (fz'.mono sub) G'a (f := f) (by simp [hU]) (by simp [hU]) Gf ft fa
      fb fc (A'.ham a aH f fH (Ne.symm fa))
    refine ⟨U, ?_, ?_, (fz'.mono sub).realises (by omega), fz''.realises (by omega)⟩
    · intro w hw
      simp only [hU, mem_insert, mem_singleton] at hw
      rcases hw with h | h | h | h | h <;> rw [h] <;> assumption
    · refine (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_four.trans (by omega)))
  obtain ⟨S6, s6, c6, -, r6⟩ := six
  obtain ⟨U, uH, cU, r8, r10⟩ := main
  rcases he with h | h | h | h <;> subst h
  · exact ⟨S6, by omega, dT S6 s6, r6⟩
  · exact ⟨U, cU, dT U uH, r8⟩
  · exact ⟨U, cU, dT U uH, r10⟩
  · obtain ⟨S', s', c', d', r'⟩ := six_avoiding Sq (by omega) A' (T := S6) (by omega)
    refine ⟨S' ∪ S6, (card_union_le _ _).trans (by omega), ?_, Realises.add Sq n0 d' r' r6⟩
    exact dT _ (union_subset s' s6)

end Spectrum
