module

public import Spectrum.Steps

/-!
# Tools on factors: decompositions of regular bipartite multigraphs, extension, exchange of two factors, composition
-/

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ}

/-! ## Regular bipartite multigraphs -/

/-- A regular bipartite multigraph is a union of perfect matchings. -/
theorem decompose (d : ℕ) : ∀ m : Fin n → Fin n → ℕ, (∀ x, ∑ y, m x y = d) → (∀ y, ∑ x, m x y = d) →
    ∃ H : Fin d → Perm (Fin n), ∀ x y, mult H x y = m x y := by
  induction d with
  | zero =>
    intro m r _
    refine ⟨fun c => c.elim0, fun x y => ?_⟩
    have : m x y = 0 := Nat.le_zero.1 ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y)).trans (r x).le)
    rw [this]
    simp [mult]
  | succ d ih =>
    intro m r c
    have hall : ∀ X : Finset (Fin n), X.card ≤ (X.biUnion fun x => univ.filter fun y => 0 < m x y).card := by
      intro X
      set Y := X.biUnion fun x => univ.filter fun y => 0 < m x y with hY
      have a : ∑ x ∈ X, ∑ y, m x y = ∑ x ∈ X, ∑ y ∈ Y, m x y := by
        refine sum_congr rfl fun x hx => (sum_subset (subset_univ Y) fun y _ hy => ?_).symm
        by_contra h
        exact hy (mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ _, Nat.pos_of_ne_zero h⟩⟩)
      have b : ∑ x ∈ X, ∑ y ∈ Y, m x y ≤ ∑ y ∈ Y, ∑ x, m x y := by
        rw [sum_comm]
        exact sum_le_sum fun y _ => sum_le_sum_of_subset (subset_univ X)
      rw [sum_congr rfl fun x _ => r x] at a
      rw [sum_congr rfl fun y _ => c y] at b
      rw [← a] at b
      simp only [sum_const, smul_eq_mul] at b
      exact Nat.le_of_mul_le_mul_right b (Nat.succ_pos d)
    obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
    set P : Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj) with hP
    have pos : ∀ x, 0 < m x (P x) := fun x => (mem_filter.1 (mem x)).2
    set m' : Fin n → Fin n → ℕ := fun x y => m x y - if P x = y then 1 else 0 with hm'
    have le : ∀ x y, (if P x = y then 1 else 0) ≤ m x y := by
      intro x y
      split_ifs with h
      · exact h ▸ pos x
      · exact Nat.zero_le _
    have add : ∀ x y, m' x y + (if P x = y then 1 else 0) = m x y := fun x y => Nat.sub_add_cancel (le x y)
    obtain ⟨H, hH⟩ := ih m' (fun x => by
        have h : ∑ y, m' x y + ∑ y, (if P x = y then 1 else 0) = d + 1 := by
          rw [← sum_add_distrib, sum_congr rfl fun y _ => add x y, r x]
        rw [sum_ite_eq, if_pos (mem_univ _)] at h
        omega) (fun y => by
        have h : ∑ x, m' x y + ∑ x, (if P x = y then 1 else 0) = d + 1 := by
          rw [← sum_add_distrib, sum_congr rfl fun x _ => add x y, c y]
        have e : ∑ x, (if P x = y then 1 else 0) = 1 := by
          rw [sum_congr rfl fun x _ => if_congr (Equiv.apply_eq_iff_eq_symm_apply P) rfl rfl, sum_ite_eq',
            if_pos (mem_univ _)]
        omega)
    refine ⟨Fin.cons P H, fun x y => ?_⟩
    have : mult (Fin.cons P H : Fin (d + 1) → Perm (Fin n)) x y = (if P x = y then 1 else 0) + mult H x y := by
      unfold mult
      rw [card_filter, card_filter, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [this, hH, add_comm, add]

/-! ## Factors and symbols -/

section Square

variable {J : Fin n → Fin n → Fin n} {F : Fin n → Perm (Fin n)}

theorem sym_iff (S : Square J F) (x y a : Fin n) : J x y = a ↔ y = F a x := by
  constructor
  · intro h
    exact S.latin.1 x (h.trans (S.cell a x).symm)
  · rintro rfl
    exact S.cell a x

/-- The symbols on a factor. -/
def syms (J : Fin n → Fin n → Fin n) (N : Perm (Fin n)) : Finset (Fin n) := univ.image fun x => J x (N x)

theorem nsym_eq (N : Perm (Fin n)) : nsym J N = (syms J N).card := rfl

theorem mem_syms (S : Square J F) (N : Perm (Fin n)) (a : Fin n) : a ∈ syms J N ↔ ∃ x, N x = F a x := by
  unfold syms
  simp only [mem_image, mem_univ, true_and, sym_iff S]

theorem syms_F (S : Square J F) (n0 : 0 < n) (a : Fin n) : syms J (F a) = {a} := by
  ext b
  rw [mem_singleton, syms, mem_image]
  constructor
  · rintro ⟨x, -, h⟩
    rw [S.cell] at h; exact h.symm
  · rintro rfl
    exact ⟨⟨0, n0⟩, mem_univ _, S.cell _ _⟩

/-- A factor with one symbol `a` consists of the cells of `a`. -/
theorem eq_of_syms (S : Square J F) {N : Perm (Fin n)} {a : Fin n} (h : ∀ x, J x (N x) = a) : N = F a :=
  Equiv.ext fun x => (sym_iff S x (N x) a).1 (h x)

theorem nsym_pos (N : Perm (Fin n)) (n0 : 0 < n) : 0 < nsym J N := by
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  exact card_pos.2 (univ_nonempty.image _)

/-! ## Extension and composition -/

theorem mult_rows (G : Fin n → Perm (Fin n)) (T : Finset (Fin n)) (x : Fin n) :
    ∑ y, (T.filter fun c => G c x = y).card = T.card :=
  (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm

theorem mult_cols (G : Fin n → Perm (Fin n)) (T : Finset (Fin n)) (y : Fin n) :
    ∑ x, (T.filter fun c => G c x = y).card = T.card := by
  simp only [card_filter]
  rw [sum_comm]
  have : ∀ c : Fin n, ∑ x, (if G c x = y then 1 else 0) = 1 := fun c => by
    rw [sum_congr rfl fun x _ => if_congr (Equiv.apply_eq_iff_eq_symm_apply (G c)) rfl rfl, sum_ite_eq',
      if_pos (mem_univ _)]
  rw [sum_congr rfl fun c _ => this c]
  simp

theorem mult_split (G : Fin n → Perm (Fin n)) (T : Finset (Fin n)) (x y : Fin n) :
    mult G x y = (T.filter fun c => G c x = y).card + (Tᶜ.filter fun c => G c x = y).card := by
  unfold mult
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union, union_compl]

/-- Disjoint factors `N c`, `c ∈ T`, contained in the graph of the symbols of `U`, can be completed. -/
theorem extend (U T : Finset (Fin n)) (TU : T ⊆ U) (N : Fin n → Perm (Fin n))
    (h : ∀ x y, (T.filter fun c => N c x = y).card ≤ (U.filter fun a => F a x = y).card) :
    ∃ G : Fin n → Perm (Fin n), (∀ c ∈ T, G c = N c) ∧ (∀ c ∉ U, G c = F c) ∧ ∀ x y, mult G x y = mult F x y := by
  set m : Fin n → Fin n → ℕ := fun x y => (U.filter fun a => F a x = y).card - (T.filter fun c => N c x = y).card
    with hm
  have add : ∀ x y, m x y + (T.filter fun c => N c x = y).card = (U.filter fun a => F a x = y).card := fun x y =>
    Nat.sub_add_cancel (h x y)
  have cu : (U \ T).card + T.card = U.card := card_sdiff_add_card_eq_card TU
  obtain ⟨H, hH⟩ := decompose (U \ T).card m (fun x => by
      have q : ∑ y, m x y + ∑ y, (T.filter fun c => N c x = y).card = U.card := by
        rw [← sum_add_distrib, sum_congr rfl fun y _ => add x y, mult_rows]
      rw [mult_rows] at q
      omega) (fun y => by
      have q : ∑ x, m x y + ∑ x, (T.filter fun c => N c x = y).card = U.card := by
        rw [← sum_add_distrib, sum_congr rfl fun x _ => add x y, mult_cols]
      rw [mult_cols] at q
      omega)
  set e : {c // c ∈ U \ T} ≃ Fin (U \ T).card := (U \ T).equivFin with he
  set G : Fin n → Perm (Fin n) := fun c => if c ∈ T then N c else if h : c ∈ U \ T then H (e ⟨c, h⟩) else F c with hG
  have gT : ∀ c ∈ T, G c = N c := fun c hc => if_pos hc
  have gU : ∀ c ∉ U, G c = F c := fun c hc => by
    have a : c ∉ T := fun q => hc (TU q)
    have b : c ∉ U \ T := fun q => hc (mem_sdiff.1 q).1
    simp only [hG, if_neg a, dif_neg b]
  refine ⟨G, gT, gU, fun x y => ?_⟩
  have rest : ((U \ T).filter fun c => G c x = y).card = mult H x y := by
    unfold mult
    refine card_bij (fun c hc => e ⟨c, (mem_filter.1 hc).1⟩) (fun c hc => ?_) (fun a _ b _ q => ?_) fun i hi => ?_
    · obtain ⟨c1, c2⟩ := mem_filter.1 hc
      have a : c ∉ T := (mem_sdiff.1 c1).2
      simp only [hG, if_neg a, dif_pos c1] at c2
      exact mem_filter.2 ⟨mem_univ _, c2⟩
    · exact congrArg Subtype.val (e.injective q)
    · have c1 := (e.symm i).2
      have a : (e.symm i).1 ∉ T := (mem_sdiff.1 c1).2
      refine ⟨(e.symm i).1, mem_filter.2 ⟨c1, ?_⟩, e.apply_symm_apply i⟩
      simp only [hG, if_neg a, dif_pos c1, Subtype.coe_eta, Equiv.apply_symm_apply]
      exact (mem_filter.1 hi).2
  have inT : (T.filter fun c => G c x = y) = T.filter fun c => N c x = y :=
    filter_congr fun c hc => by rw [gT c hc]
  have inU : (U.filter fun c => G c x = y).card = (U.filter fun a => F a x = y).card := by
    have d : (U.filter fun c => G c x = y) = ((U \ T).filter fun c => G c x = y) ∪ T.filter fun c => G c x = y := by
      rw [← filter_union, sdiff_union_of_subset TU]
    rw [d, card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), rest, hH, inT, add]
  have out : (Uᶜ.filter fun c => G c x = y) = Uᶜ.filter fun c => F c x = y :=
    filter_congr fun c hc => by rw [gU c (mem_compl.1 hc)]
  rw [mult_split G U, mult_split F U, inU, out]

theorem Realises.mono {S T : Finset (Fin n)} {e : ℕ} (h : Realises J F S e) (ST : S ⊆ T) : Realises J F T e := by
  obtain ⟨G, g, m, x⟩ := h
  exact ⟨G, fun c hc => g c fun q => hc (ST q), m, x⟩

theorem exc_on (Sq : Square J F) (n0 : 0 < n) {S : Finset (Fin n)} {G : Fin n → Perm (Fin n)}
    (g : ∀ c ∉ S, G c = F c) : exc J G = ∑ c ∈ S, (nsym J (G c) - 1) := by
  refine (sum_subset (subset_univ S) fun c _ hc => ?_).symm
  simp [g c hc, nsym_eq, syms_F Sq n0]

/-- Disjoint sets of symbols add their excesses. -/
theorem Realises.add (Sq : Square J F) (n0 : 0 < n) {S T : Finset (Fin n)} (d : Disjoint S T) {e f : ℕ}
    (h : Realises J F S e) (k : Realises J F T f) : Realises J F (S ∪ T) (e + f) := by
  obtain ⟨G, g, m, x⟩ := h
  obtain ⟨H, hh, l, y⟩ := k
  set M : Fin n → Perm (Fin n) := fun c => if c ∈ S then G c else H c with hM
  have mS : ∀ c ∈ S, M c = G c := fun c hc => if_pos hc
  have mT : ∀ c ∈ T, M c = H c := fun c hc => if_neg fun q => disjoint_left.1 d q hc
  have mO : ∀ c ∉ S ∪ T, M c = F c := by
    intro c hc
    rw [mem_union, not_or] at hc
    exact (if_neg hc.1).trans (hh c hc.2)
  have part : ∀ (S : Finset (Fin n)) (G : Fin n → Perm (Fin n)), (∀ c ∉ S, G c = F c) →
      (∀ x y, mult G x y = mult F x y) → ∀ x y, (S.filter fun c => G c x = y).card =
        (S.filter fun c => F c x = y).card := by
    intro S G g m x y
    have a := m x y
    rw [mult_split G S, mult_split F S] at a
    have b : (Sᶜ.filter fun c => G c x = y) = Sᶜ.filter fun c => F c x = y :=
      filter_congr fun c hc => by rw [g c (mem_compl.1 hc)]
    rw [b] at a
    omega
  refine ⟨M, mO, fun a b => ?_, ?_⟩
  · rw [mult_split M (S ∪ T), mult_split F (S ∪ T)]
    have o : ((S ∪ T)ᶜ.filter fun c => M c a = b) = (S ∪ T)ᶜ.filter fun c => F c a = b :=
      filter_congr fun c hc => by rw [mO c (mem_compl.1 hc)]
    have i : ((S ∪ T).filter fun c => M c a = b).card = ((S ∪ T).filter fun c => F c a = b).card := by
      rw [filter_union, filter_union, card_union_of_disjoint (disjoint_filter_filter d),
        card_union_of_disjoint (disjoint_filter_filter d),
        filter_congr (s := S) (q := fun c => G c a = b) fun c hc => by rw [mS c hc],
        filter_congr (s := T) (q := fun c => H c a = b) fun c hc => by rw [mT c hc],
        part S G g m, part T H hh l]
    rw [o, i]
  · rw [exc_on Sq n0 mO, sum_union d, ← x, ← y, exc_on Sq n0 g, exc_on Sq n0 hh]
    exact congrArg₂ (· + ·) (sum_congr rfl fun c hc => by rw [mS c hc]) (sum_congr rfl fun c hc => by rw [mT c hc])

/-! ## The exchange of two factors -/

/-- Exchange the cells of the factors `p` and `q` in the rows of `I`. -/
noncomputable def swapRows (G : Fin n → Perm (Fin n)) (p q : Fin n) (I : Finset (Fin n))
    (h : I.image (G p) = I.image (G q)) : Fin n → Perm (Fin n) :=
  have inj : ∀ a b : Fin n, I.image (G a) = I.image (G b) →
      Function.Injective fun x => if x ∈ I then G b x else G a x := by
    intro a b e x y hxy
    have key : ∀ x y, x ∈ I → y ∉ I → G b x ≠ G a y := by
      intro x y hx hy c
      have : G b x ∈ I.image (G a) := e ▸ mem_image_of_mem _ hx
      obtain ⟨z, hz, q⟩ := mem_image.1 this
      exact hy ((G a).injective (q.trans c) ▸ hz)
    dsimp only at hxy
    split_ifs at hxy with hx hy hy
    · exact (G b).injective hxy
    · exact absurd hxy (key x y hx hy)
    · exact absurd hxy.symm (key y x hy hx)
    · exact (G a).injective hxy
  Function.update (Function.update G p (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (inj p q h))))
    q (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (inj q p h.symm)))

section Swap

variable (G : Fin n → Perm (Fin n)) {p q : Fin n} (pq : p ≠ q) (I : Finset (Fin n)) (h : I.image (G p) = I.image (G q))

include pq

theorem swap_p (x : Fin n) : swapRows G p q I h p x = if x ∈ I then G q x else G p x := by
  unfold swapRows
  rw [Function.update_of_ne pq, Function.update_self]
  rfl

theorem swap_q (x : Fin n) : swapRows G p q I h q x = if x ∈ I then G p x else G q x := by
  unfold swapRows
  rw [Function.update_self]
  rfl

omit pq in
theorem swap_other {c : Fin n} (cp : c ≠ p) (cq : c ≠ q) : swapRows G p q I h c = G c := by
  unfold swapRows
  rw [Function.update_of_ne cq, Function.update_of_ne cp]

theorem swap_mult (x y : Fin n) : mult (swapRows G p q I h) x y = mult G x y := by
  unfold mult
  by_cases hx : x ∈ I
  · refine card_bij (fun c _ => Equiv.swap p q c) (fun c hc => ?_) (fun _ _ _ _ e => (Equiv.swap p q).injective e)
      fun c hc => ⟨Equiv.swap p q c, ?_, Equiv.swap_apply_self _ _ _⟩
    all_goals have v : ∀ c, swapRows G p q I h c x = G (Equiv.swap p q c) x := fun c => by
                by_cases cp : c = p
                · rw [cp, swap_p G pq, if_pos hx, Equiv.swap_apply_left]
                by_cases cq : c = q
                · rw [cq, swap_q G pq, if_pos hx, Equiv.swap_apply_right]
                rw [swap_other G I h cp cq, Equiv.swap_apply_of_ne_of_ne cp cq]
    · exact mem_filter.2 ⟨mem_univ _, (v c).symm.trans (mem_filter.1 hc).2⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [v, Equiv.swap_apply_self]
      exact (mem_filter.1 hc).2
  · refine congrArg card (filter_congr fun c _ => ?_)
    have v : swapRows G p q I h c x = G c x := by
      by_cases cp : c = p
      · rw [cp, swap_p G pq, if_neg hx]
      by_cases cq : c = q
      · rw [cq, swap_q G pq, if_neg hx]
      rw [swap_other G I h cp cq]
    rw [v]

theorem swap_exc (J : Fin n → Fin n → Fin n) (n0 : 0 < n) :
    exc J (swapRows G p q I h) + (nsym J (G p) + nsym J (G q)) =
      exc J G + (nsym J (swapRows G p q I h p) + nsym J (swapRows G p q I h q)) := by
  set G' := swapRows G p q I h with hG'
  have split : ∀ f : Fin n → ℕ, ∑ c, f c = f p + f q + ∑ c ∈ (univ.erase p).erase q, f c := by
    intro f
    rw [← add_sum_erase univ f (mem_univ p),
      ← add_sum_erase (univ.erase p) f (mem_erase.2 ⟨pq.symm, mem_univ _⟩), add_assoc]
  unfold exc
  rw [split, split]
  have rest : ∑ c ∈ (univ.erase p).erase q, (nsym J (G' c) - 1) = ∑ c ∈ (univ.erase p).erase q, (nsym J (G c) - 1) := by
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨cq, hc⟩ := mem_erase.1 hc
    rw [hG', swap_other G I h (mem_erase.1 hc).1 cq]
  rw [rest]
  have a := nsym_pos (J := J) (G p) n0
  have b := nsym_pos (J := J) (G q) n0
  have c := nsym_pos (J := J) (G' p) n0
  have d := nsym_pos (J := J) (G' q) n0
  omega

end Swap

/-- The exchange with the cells of a symbol `d` which is not on the factor `p`: the excess increases by `1 + s`, where `s` is the
number of symbols of the factor `p` which are met both in `I` and outside. -/
theorem exchange (Sq : Square J F) (n0 : 0 < n) (G : Fin n → Perm (Fin n)) {p q d : Fin n} (pq : p ≠ q)
    (qd : G q = F d) (nd : d ∉ syms J (G p)) (I : Finset (Fin n)) (h : I.image (G p) = I.image (G q))
    (Ine : I.Nonempty) (Ic : Iᶜ.Nonempty) :
    exc J (swapRows G p q I h) = exc J G + 1 +
      ((I.image fun x => J x (G p x)) ∩ (Iᶜ.image fun x => J x (G p x))).card := by
  set A := I.image fun x => J x (G p x) with hA
  set B := Iᶜ.image fun x => J x (G p x) with hB
  have dv : ∀ x, J x (G q x) = d := fun x => by rw [qd]; exact Sq.cell d x
  have split : ∀ f : Fin n → Fin n, univ.image f = I.image f ∪ Iᶜ.image f := fun f => by
    rw [← image_union, union_compl]
  have sp : syms J (G p) = A ∪ B := split _
  have dA : d ∉ A := fun c => nd (sp ▸ mem_union_left _ c)
  have dB : d ∉ B := fun c => nd (sp ▸ mem_union_right _ c)
  have cst : ∀ T : Finset (Fin n), T.Nonempty → (T.image fun x => J x (G q x)) = {d} := by
    intro T hT
    refine eq_singleton_iff_nonempty_unique_mem.2 ⟨hT.image _, fun y hy => ?_⟩
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    exact dv x
  have np : syms J (swapRows G p q I h p) = insert d B := by
    have c : syms J (swapRows G p q I h p) = (I.image fun x => J x (swapRows G p q I h p x)) ∪
        Iᶜ.image fun x => J x (swapRows G p q I h p x) := split _
    have e1 : (I.image fun x => J x (swapRows G p q I h p x)) = {d} := by
      rw [image_congr (g := fun x => J x (G q x)) fun x hx => by rw [swap_p G pq, if_pos (mem_coe.1 hx)]]
      exact cst I Ine
    have e2 : (Iᶜ.image fun x => J x (swapRows G p q I h p x)) = B :=
      image_congr fun x hx => by rw [swap_p G pq, if_neg (mem_compl.1 (mem_coe.1 hx))]
    rw [c, e1, e2, insert_eq]
  have nq : syms J (swapRows G p q I h q) = insert d A := by
    have c : syms J (swapRows G p q I h q) = (I.image fun x => J x (swapRows G p q I h q x)) ∪
        Iᶜ.image fun x => J x (swapRows G p q I h q x) := split _
    have e1 : (Iᶜ.image fun x => J x (swapRows G p q I h q x)) = {d} := by
      rw [image_congr (g := fun x => J x (G q x)) fun x hx => by rw [swap_q G pq, if_neg (mem_compl.1 (mem_coe.1 hx))]]
      exact cst Iᶜ Ic
    have e2 : (I.image fun x => J x (swapRows G p q I h q x)) = A :=
      image_congr fun x hx => by rw [swap_q G pq, if_pos (mem_coe.1 hx)]
    rw [c, e1, e2, insert_eq, union_comm]
  have e := swap_exc G pq I h J n0
  have sq : nsym J (G q) = 1 := by rw [qd, nsym_eq, syms_F Sq n0, card_singleton]
  rw [sq, nsym_eq (J := J) (G p), nsym_eq (J := J) (swapRows G p q I h p), nsym_eq (J := J) (swapRows G p q I h q),
    np, nq, sp, card_insert_of_notMem dA, card_insert_of_notMem dB] at e
  have u := card_union_add_card_inter A B
  omega

end Square

end Spectrum
