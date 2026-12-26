module

public import Spectrum.Statement

/-!
# The value `n + 1` is impossible for every Latin square

`pairs_ne`. For prime orders this is also a part of `theoremSharp`.
-/

@[expose] public section

open Finset

namespace Spectrum

variable {n : ℕ}

/-- The cells of the symbol `a`: one in each row. -/
theorem card_symbol {J : Fin n → Fin n → Fin n} (hJ : IsLatin J) (a : Fin n) :
    (univ.filter fun p : Fin n × Fin n => J p.1 p.2 = a).card = n := by
  have b : ∀ x, ∃ y, J x y = a := fun x => (Finite.injective_iff_surjective.1 (hJ.1 x)) a
  choose y hy using b
  have e : (univ.filter fun p : Fin n × Fin n => J p.1 p.2 = a) = univ.image fun x => (x, y x) := by
    ext ⟨x, z⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    exact ⟨fun h => ⟨x, rfl, hJ.1 x ((hy x).trans h.symm)⟩, fun ⟨w, h1, h2⟩ => by rw [← h1, ← h2]; exact hy w⟩
  rw [e, card_image_of_injective _ fun x x' h => (Prod.mk.inj h).1, card_univ, Fintype.card_fin]

/-- **The value `n + 1` is impossible.** -/
theorem pairs_ne (J K : Fin n → Fin n → Fin n) (hJ : IsLatin J) (hK : IsLatin K) : pairs J K ≠ n + 1 := by
  classical
  intro h
  set P := univ.image fun p : Fin n × Fin n => (J p.1 p.2, K p.1 p.2) with hP
  have card : P.card = n + 1 := h
  -- the symbols of `J` on the symbol `b` of `K`
  set N : Fin n → Finset (Fin n) := fun b => univ.filter fun a => (a, b) ∈ P with hN
  have memN : ∀ a b, a ∈ N b ↔ ∃ x y, J x y = a ∧ K x y = b := fun a b => by
    simp only [hN, hP, mem_filter, mem_univ, true_and, mem_image, Prod.exists, Prod.mk.injEq]
  have sum : ∑ b, (N b).card = n + 1 := by
    rw [← card, card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) fun _ _ => mem_univ _]
    refine sum_congr rfl fun b _ => card_bij (fun a _ => (a, b)) (fun a ha => ?_) (fun _ _ _ _ e => (Prod.mk.inj e).1) fun p hp => ?_
    · exact mem_filter.2 ⟨(mem_filter.1 ha).2, rfl⟩
    · obtain ⟨p1, p2⟩ := mem_filter.1 hp
      have e : (p.1, b) = p := Prod.ext rfl p2.symm
      exact ⟨p.1, mem_filter.2 ⟨mem_univ _, e ▸ p1⟩, e⟩
  have pos : ∀ b, 1 ≤ (N b).card := fun b => by
    have c := card_symbol hK b
    have n0 : 0 < n := b.pos
    obtain ⟨p, hp⟩ := card_pos.1 (c ▸ n0)
    exact card_pos.2 ⟨J p.1 p.2, (memN _ _).2 ⟨p.1, p.2, rfl, (mem_filter.1 hp).2⟩⟩
  -- one symbol `b₀` has two, the other ones have one
  have ex : ∑ b, ((N b).card - 1) = 1 := by
    have t : ∑ b, ((N b).card - 1) + ∑ _b : Fin n, 1 = ∑ b, (N b).card := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun b _ => Nat.sub_add_cancel (pos b)
    rw [sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at t
    omega
  obtain ⟨b₀, -, hb₀⟩ : ∃ b ∈ univ, (N b).card - 1 ≠ 0 := by
    by_contra q
    push Not at q
    rw [sum_eq_zero q] at ex
    exact absurd ex (by norm_num)
  have rest : ∑ b ∈ univ.erase b₀, ((N b).card - 1) + ((N b₀).card - 1) = 1 := by rw [sum_erase_add _ _ (mem_univ _), ex]
  have one : ∀ b ≠ b₀, (N b).card = 1 := fun b ne => by
    have z : (N b).card - 1 ≤ ∑ b ∈ univ.erase b₀, ((N b).card - 1) :=
      single_le_sum (f := fun b => (N b).card - 1) (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨ne, mem_univ _⟩)
    have := pos b
    omega
  choose a ha using fun b : {b // b ≠ b₀} => card_eq_one.1 (one b.1 b.2)
  -- the cells of `b` are all the cells of `a b`
  have same : ∀ (b : {b // b ≠ b₀}) x y, J x y = a b → K x y = b.1 := by
    intro b x y e
    have sub : (univ.filter fun p : Fin n × Fin n => K p.1 p.2 = b.1) ⊆ univ.filter fun p : Fin n × Fin n => J p.1 p.2 = a b := by
      intro p hp
      have m : J p.1 p.2 ∈ N b.1 := (memN _ _).2 ⟨p.1, p.2, rfl, (mem_filter.1 hp).2⟩
      rw [ha b] at m
      exact mem_filter.2 ⟨mem_univ _, mem_singleton.1 m⟩
    have eq := eq_of_subset_of_card_le sub (by rw [card_symbol hJ, card_symbol hK])
    have : (x, y) ∈ univ.filter fun p : Fin n × Fin n => J p.1 p.2 = a b := mem_filter.2 ⟨mem_univ _, e⟩
    rw [← eq] at this
    exact (mem_filter.1 this).2
  have cell : ∀ b : {b // b ≠ b₀}, ∃ x y, J x y = a b ∧ K x y = b.1 := fun b =>
    (memN _ _).1 (by rw [ha b]; exact mem_singleton_self _)
  have inj : Function.Injective a := by
    intro b b' e
    obtain ⟨x, y, h1, h2⟩ := cell b
    exact Subtype.ext (h2.symm.trans (same b' x y (h1.trans e)))
  have disj : Disjoint (univ.image a) (N b₀) := by
    refine disjoint_left.2 fun c hc hc' => ?_
    obtain ⟨b, -, rfl⟩ := mem_image.1 hc
    obtain ⟨x, y, h1, h2⟩ := (memN _ _).1 hc'
    exact b.2 ((same b x y h1).symm.trans h2)
  have c := card_le_univ (univ.image a ∪ N b₀)
  rw [card_union_of_disjoint disj, card_image_of_injective _ inj, card_univ, Fintype.card_fin,
    show Fintype.card {b // b ≠ b₀} = n - 1 by rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]] at c
  have := b₀.pos
  omega

end Spectrum
