module

public import Spectrum.Small.Basic
public import Spectrum.Main

/-!
# Theorem B: for the addition table of a prime order, the values `p + 1, ..., p + 5` and `p + 7` are impossible
-/

@[expose] public section

namespace Spectrum

open Finset Equiv
open scoped Classical

variable {n : ℕ}

/-- A set of rows invariant under a nonzero translation of `ℤ/p` is empty or everything. -/
theorem translation_invariant {p : ℕ} (pp : p.Prime) (h : Fin p) (hne : ∀ x : Fin p, x + h ≠ x) (I : Finset (Fin p))
    (inv : ∀ x ∈ I, x + h ∈ I) (ne : I.Nonempty) : I = univ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := pp.pos; omega⟩
  have h0 : h ≠ 0 := fun e => hne 0 (by rw [e, add_zero])
  have : Fact (q + 1).Prime := ⟨pp⟩
  obtain ⟨x, hx⟩ := ne
  have all : ∀ k : ℕ, x + k • h ∈ I := by
    intro k
    induction k with
    | zero => rwa [zero_smul, add_zero]
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc]
      exact inv _ ih
  refine eq_univ_of_forall fun y => ?_
  have top : y - x ∈ AddSubgroup.zmultiples h := by
    rw [zmultiples_eq_top_of_prime_card (p := q + 1) (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]) h0]
    exact AddSubgroup.mem_top _
  obtain ⟨k, hk⟩ := (isOfFinAddOrder_of_finite h).mem_multiples_iff_mem_zmultiples.2 top
  have e : x + k • h = y := by
    change k • h = y - x at hk
    rw [hk, add_sub_cancel]
  exact e ▸ all k

section
variable {p : ℕ} (pp : p.Prime) {F : Fin p → Perm (Fin p)} (S : Square (fun x y : Fin p => x + y) F)

include pp S

theorem col_eq (a x : Fin p) : x + F a x = a := S.cell a x

/-- In the addition table of a prime order a factor with two symbols does not exist. -/
theorem three_syms (N : Perm (Fin p)) (two : 1 < nsym (fun x y : Fin p => x + y) N) :
    3 ≤ nsym (fun x y : Fin p => x + y) N := by
  by_contra c
  have c2 : (syms (fun x y : Fin p => x + y) N).card = 2 := by
    rw [nsym_eq] at two c; omega
  obtain ⟨a, t, at', e⟩ := card_eq_two.1 c2
  have : NeZero p := ⟨pp.ne_zero⟩
  have vals : ∀ x, x + N x = a ∨ x + N x = t := by
    intro x
    have : x + N x ∈ syms (fun x y : Fin p => x + y) N := mem_image.2 ⟨x, mem_univ _, rfl⟩
    rw [e] at this
    simpa using this
  set I := univ.filter fun x => x + N x = a with hI
  have Ine : I.Nonempty := by
    have : a ∈ syms (fun x y : Fin p => x + y) N := e ▸ mem_insert_self _ _
    obtain ⟨x, -, hx⟩ := mem_image.1 this
    exact ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  have inv : ∀ x ∈ I, x + (t - a) ∈ I := by
    intro x hx
    have xa := (mem_filter.1 hx).2
    refine mem_filter.2 ⟨mem_univ _, (vals _).resolve_right fun h => ?_⟩
    have q : N (x + (t - a)) = N x := by
      have h1 : N (x + (t - a)) = t - (x + (t - a)) := eq_sub_of_add_eq' h
      have h2 : N x = a - x := eq_sub_of_add_eq' xa
      rw [h1, h2]; abel
    have e : x + (t - a) = x := N.injective q
    rw [e, xa] at h
    exact at' h
  have all := translation_invariant pp (t - a) (fun x h => at' (by
    have : t - a = 0 := by
      have := congrArg (fun z => z - x) h
      simpa using this
    exact (sub_eq_zero.1 this).symm)) I inv Ine
  have : t ∈ syms (fun x y : Fin p => x + y) N := e ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨x, -, hx⟩ := mem_image.1 this
  have q : x ∈ I := all ▸ mem_univ x
  exact at' ((mem_filter.1 q).2.symm.trans hx)

/-- Theorem B for one order. -/
theorem sharp_one (G : Fin p → Perm (Fin p)) (m : ∀ x y, mult G x y = 1) :
    exc (fun x y : Fin p => x + y) G ∉ ({1, 2, 3, 4, 5, 7} : Finset ℕ) := by
  set J := fun x y : Fin p => x + y with hJ
  have p0 : 0 < p := pp.pos
  set M := univ.filter fun c => 1 < nsym J (G c) with hM
  have three : ∀ c ∈ M, 3 ≤ nsym J (G c) := fun c hc => three_syms pp S _ (mem_filter.1 hc).2
  have pos : ∀ c, 0 < nsym J (G c) := fun c => nsym_pos _ p0
  have exM : exc J G = ∑ c ∈ M, (nsym J (G c) - 1) := by
    refine (sum_subset (subset_univ M) fun c _ hc => ?_).symm
    have h : ¬1 < nsym J (G c) := fun q => hc (mem_filter.2 ⟨mem_univ _, q⟩)
    have := pos c
    omega
  -- the symbols of the factors with one symbol
  set Sg := Mᶜ.biUnion fun c => syms J (G c) with hSg
  have single : ∀ c ∈ Mᶜ, ∃ a, syms J (G c) = {a} ∧ G c = F a := by
    intro c hc
    have h : ¬1 < nsym J (G c) := fun q => mem_compl.1 hc (mem_filter.2 ⟨mem_univ _, q⟩)
    have one : (syms J (G c)).card = 1 := by
      have := pos c
      rw [nsym_eq] at h this; omega
    obtain ⟨a, ha⟩ := card_eq_one.1 one
    refine ⟨a, ha, eq_of_syms S fun x => ?_⟩
    have : J x (G c x) ∈ syms J (G c) := mem_image.2 ⟨x, mem_univ _, rfl⟩
    rw [ha] at this
    exact mem_singleton.1 this
  have uniq : ∀ (c c' : Fin p) (x : Fin p), G c x = G c' x → c = c' := by
    intro c c' x e
    have h := m x (G c x)
    unfold mult at h
    obtain ⟨d, hd⟩ := card_eq_one.1 h
    have a : c ∈ univ.filter fun i => G i x = G c x := mem_filter.2 ⟨mem_univ _, rfl⟩
    have b : c' ∈ univ.filter fun i => G i x = G c x := mem_filter.2 ⟨mem_univ _, e.symm⟩
    rw [hd, mem_singleton] at a b
    rw [a, b]
  -- the other factors do not meet these symbols
  have away : ∀ c ∈ M, syms J (G c) ⊆ Sgᶜ := by
    intro c hc a ha
    refine mem_compl.2 fun q => ?_
    obtain ⟨c', hc', a'⟩ := mem_biUnion.1 q
    obtain ⟨b, hb, eF⟩ := single c' hc'
    rw [hb, mem_singleton] at a'
    subst a'
    obtain ⟨x, -, hx⟩ := mem_image.1 ha
    have : G c x = G c' x := by rw [eF]; exact (sym_iff S x _ _).1 hx
    exact mem_compl.1 hc' (uniq c c' x this ▸ hc)
  have cSg : Sg.card = Mᶜ.card := by
    rw [hSg, card_biUnion, card_eq_sum_ones]
    · refine sum_congr rfl fun c hc => ?_
      obtain ⟨a, ha, -⟩ := single c hc
      rw [ha, card_singleton]
    · intro c hc c' hc' ne
      refine disjoint_left.2 fun a h h' => ne ?_
      obtain ⟨b, hb, eF⟩ := single c hc
      obtain ⟨b', hb', eF'⟩ := single c' hc'
      change a ∈ syms J (G c) at h
      change a ∈ syms J (G c') at h'
      rw [hb, mem_singleton] at h
      rw [hb', mem_singleton] at h'
      exact uniq c c' ⟨0, p0⟩ (by rw [eF, eF', ← h, ← h'])
  have rest : Sgᶜ.card = M.card := by
    have a := card_add_card_compl M
    have b := card_add_card_compl Sg
    omega
  intro bad
  have Mne : M.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro q
    rw [exM, q, sum_empty] at bad
    simp at bad
  have M3 : 3 ≤ M.card := by
    obtain ⟨c, hc⟩ := Mne
    exact (three c hc).trans ((card_le_card (away c hc)).trans_eq rest)
  have low : 2 * M.card ≤ exc J G := by
    rw [exM, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun c hc => by have := three c hc; omega
  have six : M.card = 3 → exc J G = 6 := by
    intro k
    have each : ∀ c ∈ M, nsym J (G c) - 1 = 2 := by
      intro c hc
      have a := three c hc
      have b : nsym J (G c) ≤ 3 := (card_le_card (away c hc)).trans_eq (rest.trans k)
      omega
    rw [exM, sum_congr rfl each, sum_const, k]; rfl
  simp only [mem_insert, mem_singleton] at bad
  rcases Nat.lt_or_ge M.card 4 with h | h
  · have := six (by omega)
    omega
  · omega

end

theorem pairs_eq {J K : Fin n → Fin n → Fin n} (n0 : 0 < n) (G : Fin n → Perm (Fin n)) (cell : ∀ c x, K x (G c x) = c)
    (hK : IsLatin K) : pairs J K = n + exc J G := by
  have back : ∀ x y, G (K x y) x = y := fun x y => hK.1 x (cell (K x y) x)
  have pos : ∀ c, 0 < nsym J (G c) := fun c => nsym_pos _ n0
  have sum : ∑ c, nsym J (G c) = n + exc J G := by
    have e : ∀ c, nsym J (G c) = (nsym J (G c) - 1) + 1 := fun c => by have := pos c; omega
    conv_lhs => rw [sum_congr rfl fun c _ => e c]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_comm]
    rfl
  rw [← sum]
  unfold pairs
  have img : (univ.image fun p : Fin n × Fin n => (J p.1 p.2, K p.1 p.2)) =
      univ.biUnion fun c => (syms J (G c)).image fun a => (a, c) := by
    ext ⟨a, c⟩
    unfold syms
    simp only [mem_image, mem_univ, true_and, mem_biUnion, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨x, y, e1, e2⟩
      refine ⟨c, a, ⟨x, ?_⟩, rfl, rfl⟩
      rw [← e2, back x y, e1]
    · rintro ⟨c', a', ⟨x, e⟩, rfl, rfl⟩
      exact ⟨x, G c' x, e, cell c' x⟩
  rw [img, card_biUnion]
  · refine sum_congr rfl fun c _ => ?_
    rw [nsym_eq, card_image_of_injective]
    exact fun a b h => (Prod.mk.inj h).1
  · intro c _ c' _ ne
    refine disjoint_left.2 fun q hq hq' => ne ?_
    obtain ⟨_, -, rfl⟩ := mem_image.1 hq
    obtain ⟨_, -, e⟩ := mem_image.1 hq'
    exact (Prod.mk.inj e).2.symm

theorem sharp : TheoremSharp := by
  intro p pp K hK bad
  have p0 : 0 < p := pp.pos
  have : NeZero p := ⟨pp.ne_zero⟩
  have latin : IsLatin fun x y : Fin p => x + y :=
    ⟨fun x => add_right_injective x, fun y => add_left_injective y⟩
  obtain ⟨F, S⟩ := exists_square latin
  obtain ⟨G, SK⟩ := exists_square hK
  have m : ∀ x y, mult G x y = 1 := mult_square SK
  have val : pairs (fun x y : Fin p => x + y) K = p + exc (fun x y : Fin p => x + y) G :=
    pairs_eq p0 G SK.cell hK
  refine sharp_one pp S G m ?_
  rw [val] at bad
  simp only [mem_insert, mem_singleton] at bad ⊢
  omega

end Spectrum
