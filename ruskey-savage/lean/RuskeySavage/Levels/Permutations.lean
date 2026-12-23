module

public import RuskeySavage.Tools.Choice.SmallSums

@[expose] public section

/-!
# Uniform permutations of a block

The state of a block of `6 k` pieces is a uniform permutation of its cells `(orientation, level, copy)`,
`copy ∈ {0, 1, 2}`. The role of a cell is `(orientation, level)`.

* `card_role_one`: a given piece has a given role in one state out of `2 k`;
* `card_role_two`: two different pieces have two different given roles in `9 / (6k (6k - 1))` of the states;
* `exists_state`: at most three pieces can be given any roles.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Combined.Lev

open Finset
open Classical

/-- Cells of a block: orientation, level, copy. -/
abbrev Cell (k : ℕ) := Bool × ZMod k × Fin 3

/-- Role of a cell. -/
def rol {k : ℕ} (c : Cell k) : Bool × ZMod k := (c.1, c.2.1)

variable {k : ℕ} [NeZero k]

lemma card_cell : Fintype.card (Cell k) = 6 * k := by
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool, Fintype.card_fin]; ring

lemma cells_of_role (ρ : Bool × ZMod k) : (univ.filter fun c : Cell k => rol c = ρ).card = 3 := by
  have h : (univ.filter fun c : Cell k => rol c = ρ) = (univ : Finset (Fin 3)).image fun j => (ρ.1, ρ.2, j) := by
    ext ⟨a, b, j⟩
    rw [mem_image]
    constructor
    · intro h
      have h1 : (a, b) = ρ := (mem_filter.1 h).2
      exact ⟨j, mem_univ _, by rw [← h1]⟩
    · rintro ⟨j', -, h⟩
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← h]; rfl
  rw [h, card_image_of_injective _ fun i j h => by simpa using h]; simp

/-- Extension of a partial injection. -/
lemma exists_perm {γ : Type} [Fintype γ] [DecidableEq γ] (s : Finset γ) (f : γ → γ) (hf : Set.InjOn f s) :
    ∃ σ : Equiv.Perm γ, ∀ c ∈ s, σ c = f c := by
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset γ)) (by simp) (s := s) (f := f)
    (subset_univ _) hf
  exact ⟨g.trans (Equiv.subtypeUnivEquiv fun x => mem_univ x), fun c hc => hg c hc⟩

section Count

variable {γ : Type} [Fintype γ] [DecidableEq γ]

/-- States that send `c` to `d`. -/
lemma card_send (c d : γ) : (univ.filter fun σ : Equiv.Perm γ => σ c = d).card * Fintype.card γ =
    Fintype.card (Equiv.Perm γ) := by
  have h1 : ∀ d', (univ.filter fun σ : Equiv.Perm γ => σ c = d').card =
      (univ.filter fun σ : Equiv.Perm γ => σ c = d).card := by
    intro d'
    refine card_bij (fun σ _ => Equiv.swap d d' * σ) (fun σ hσ => ?_) (fun σ _ τ _ h => mul_left_cancel h)
      fun σ hσ => ⟨Equiv.swap d d' * σ, ?_, ?_⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [Equiv.Perm.mul_apply, (mem_filter.1 hσ).2, Equiv.swap_apply_right]
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [Equiv.Perm.mul_apply, (mem_filter.1 hσ).2, Equiv.swap_apply_left]
    · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have h2 : Fintype.card (Equiv.Perm γ) = ∑ d', (univ.filter fun σ : Equiv.Perm γ => σ c = d').card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm γ => σ c) fun _ _ => mem_coe.2 (mem_univ _)
  rw [h2, sum_congr rfl fun d' _ => h1 d', sum_const, card_univ, smul_eq_mul, mul_comm]

/-- States that send `c, c'` to `d, d'`. -/
lemma card_send_two {c c' d d' : γ} (hc : c ≠ c') (hd : d ≠ d') :
    (univ.filter fun σ : Equiv.Perm γ => σ c = d ∧ σ c' = d').card * (Fintype.card γ * (Fintype.card γ - 1)) =
      Fintype.card (Equiv.Perm γ) := by
  have h1 : ∀ p ∈ (univ : Finset γ).offDiag, (univ.filter fun σ : Equiv.Perm γ => σ c = p.1 ∧ σ c' = p.2).card =
      (univ.filter fun σ : Equiv.Perm γ => σ c = d ∧ σ c' = d').card := by
    rintro ⟨e, e'⟩ hp
    have he : e ≠ e' := (mem_offDiag.1 hp).2.2
    obtain ⟨π, hπ⟩ := exists_perm {e, e'} (fun x => if x = e then d else d') (by
      intro x hx y hy h
      have hx' : x = e ∨ x = e' := by simpa using hx
      have hy' : y = e ∨ y = e' := by simpa using hy
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · rfl
      · simp only [if_true, if_neg he.symm] at h; exact absurd h hd
      · simp only [if_true, if_neg he.symm] at h; exact absurd h.symm hd
      · rfl)
    have p1 : π e = d := by rw [hπ e (by simp), if_pos rfl]
    have p2 : π e' = d' := by rw [hπ e' (by simp), if_neg he.symm]
    refine card_bij (fun σ _ => π * σ) (fun σ hσ => ?_) (fun σ _ τ _ h => mul_left_cancel h)
      fun σ hσ => ⟨π⁻¹ * σ, ?_, ?_⟩
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hσ
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, h1]; exact p1
      · rw [Equiv.Perm.mul_apply, h2]; exact p2
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hσ
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, h1]
        show π.symm d = e
        rw [← p1]; exact π.symm_apply_apply e
      · rw [Equiv.Perm.mul_apply, h2]
        show π.symm d' = e'
        rw [← p2]; exact π.symm_apply_apply e'
    · rw [mul_inv_cancel_left]
  have h2 : Fintype.card (Equiv.Perm γ) =
      ∑ p ∈ (univ : Finset γ).offDiag, (univ.filter fun σ : Equiv.Perm γ => σ c = p.1 ∧ σ c' = p.2).card := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm γ => (σ c, σ c'))
      (t := (univ : Finset γ).offDiag) fun σ _ => mem_coe.2 (mem_offDiag.2 ⟨mem_univ _, mem_univ _,
        fun h => hc (σ.injective h)⟩)]
    exact sum_congr rfl fun p _ => congrArg Finset.card (filter_congr fun σ _ => Prod.ext_iff)
  rw [h2, sum_congr rfl h1, sum_const, offDiag_card, card_univ, smul_eq_mul, mul_comm, Nat.mul_sub_one]

/-! Roles: a map with fibres of size `m`. -/

variable {Λ : Type} [DecidableEq Λ] {g : γ → Λ} {m : ℕ} (hg : ∀ ρ, (univ.filter fun d => g d = ρ).card = m)
include hg

lemma card_map_one (c : γ) (ρ : Λ) : (univ.filter fun σ : Equiv.Perm γ => g (σ c) = ρ).card * Fintype.card γ =
    m * Fintype.card (Equiv.Perm γ) := by
  have h1 : (univ.filter fun σ : Equiv.Perm γ => g (σ c) = ρ).card =
      ∑ d ∈ univ.filter (fun d => g d = ρ), (univ.filter fun σ : Equiv.Perm γ => σ c = d).card := by
    rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm γ => σ c)
      (t := univ.filter fun d => g d = ρ) fun σ hσ =>
        mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hσ)).2⟩)]
    refine sum_congr rfl fun d hd => ?_
    congr 1; ext σ
    rw [mem_filter, mem_filter, mem_filter]
    exact ⟨fun h => ⟨mem_univ _, h.2⟩, fun h => ⟨⟨mem_univ _, (congrArg g h.2).trans (mem_filter.1 hd).2⟩, h.2⟩⟩
  rw [h1, sum_mul, sum_congr rfl fun d _ => card_send c d, sum_const, hg, smul_eq_mul]

lemma card_map_two {c c' : γ} (hc : c ≠ c') {ρ ρ' : Λ} (hρ : ρ ≠ ρ') :
    (univ.filter fun σ : Equiv.Perm γ => g (σ c) = ρ ∧ g (σ c') = ρ').card *
      (Fintype.card γ * (Fintype.card γ - 1)) = m * m * Fintype.card (Equiv.Perm γ) := by
  let D := (univ.filter fun d => g d = ρ) ×ˢ univ.filter fun d => g d = ρ'
  have h1 : (univ.filter fun σ : Equiv.Perm γ => g (σ c) = ρ ∧ g (σ c') = ρ').card =
      ∑ p ∈ D, (univ.filter fun σ : Equiv.Perm γ => σ c = p.1 ∧ σ c' = p.2).card := by
    rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm γ => (σ c, σ c')) (t := D) fun σ hσ => by
        obtain ⟨-, h1, h2⟩ := mem_filter.1 (mem_coe.1 hσ)
        exact mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩⟩)]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    congr 1; ext σ
    rw [mem_filter, mem_filter, mem_filter]
    constructor
    · rintro ⟨-, h⟩; exact ⟨mem_univ _, congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rintro ⟨-, h3, h4⟩
      exact ⟨⟨mem_univ _, (congrArg g h3).trans (mem_filter.1 h1).2, (congrArg g h4).trans (mem_filter.1 h2).2⟩,
        Prod.ext h3 h4⟩
  have h2 : ∀ p ∈ D, (univ.filter fun σ : Equiv.Perm γ => σ c = p.1 ∧ σ c' = p.2).card *
      (Fintype.card γ * (Fintype.card γ - 1)) = Fintype.card (Equiv.Perm γ) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    exact card_send_two hc fun h => hρ (by rw [← (mem_filter.1 h1).2, ← (mem_filter.1 h2).2, h])
  rw [h1, sum_mul, sum_congr rfl h2, sum_const, card_product, hg, hg, smul_eq_mul]

end Count

/-- **One piece, one role.** -/
lemma card_role_one (c : Cell k) (ρ : Bool × ZMod k) :
    (univ.filter fun σ : Equiv.Perm (Cell k) => rol (σ c) = ρ).card * (2 * k) =
      Fintype.card (Equiv.Perm (Cell k)) := by
  have h := card_map_one cells_of_role c ρ
  rw [card_cell] at h
  have h1 : 3 * ((univ.filter fun σ : Equiv.Perm (Cell k) => rol (σ c) = ρ).card * (2 * k)) =
      3 * Fintype.card (Equiv.Perm (Cell k)) := by rw [← h]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1

/-- **Two pieces, two different roles.** -/
lemma card_role_two {c c' : Cell k} (hc : c ≠ c') {ρ ρ' : Bool × ZMod k} (hρ : ρ ≠ ρ') :
    (univ.filter fun σ : Equiv.Perm (Cell k) => rol (σ c) = ρ ∧ rol (σ c') = ρ').card * (6 * k * (6 * k - 1)) =
      9 * Fintype.card (Equiv.Perm (Cell k)) := by
  have h := card_map_two cells_of_role hc hρ
  rwa [card_cell] at h

/-- **At most three pieces with given roles.** `z s` are cells, `r s` the roles; `S` tells which `s` count. -/
lemma exists_state (S : Finset (Fin 3)) (z : Fin 3 → Cell k) (r : Fin 3 → Bool × ZMod k)
    (h : ∀ s ∈ S, ∀ s' ∈ S, z s = z s' → r s = r s') :
    ∃ σ : Equiv.Perm (Cell k), ∀ s ∈ S, rol (σ (z s)) = r s := by
  -- a representative for each cell
  let rep : Cell k → Fin 3 := fun c => if h : ∃ s ∈ S, z s = c then h.choose else 0
  have hrep : ∀ s ∈ S, rep (z s) ∈ S ∧ z (rep (z s)) = z s := by
    intro s hs
    have h' : ∃ s' ∈ S, z s' = z s := ⟨s, hs, rfl⟩
    simp only [rep, dif_pos h']
    exact h'.choose_spec
  obtain ⟨σ, hσ⟩ := exists_perm (S.image z) (fun c => ((r (rep c)).1, (r (rep c)).2, rep c)) (by
    intro c hc c' hc' h'
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (mem_coe.1 hc)
    obtain ⟨s', hs', rfl⟩ := mem_image.1 (mem_coe.1 hc')
    simp only [Prod.mk.injEq] at h'
    rw [← (hrep s hs).2, ← (hrep s' hs').2, h'.2.2])
  refine ⟨σ, fun s hs => ?_⟩
  rw [hσ _ (mem_image_of_mem _ hs)]
  show ((r (rep (z s))).1, (r (rep (z s))).2) = r s
  rw [Prod.mk.eta]
  exact h _ (hrep s hs).1 _ hs (hrep s hs).2

end Combined.Lev
