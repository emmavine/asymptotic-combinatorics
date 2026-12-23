module

public import RuskeySavage.Foundations.Brouwer.Dominance
public import RuskeySavage.Foundations.Brouwer.Sperner

@[expose] public section

/-!
# Scarf's lemma
-/

open Finset Sum

noncomputable section

namespace RuskeySavage.Scarf

open Dominance Sperner

variable {I T Γ : Type} [DecidableEq I] [Fintype I] [Fintype T] [DecidableEq T]
  [LinearOrder Γ] (r : I → I ⊕ T → Γ)

structure Orders : Prop where
  inj : ∀ i, Function.Injective (r i)
  low : ∀ i t, r i (inl i) < r i (inr t)
  high : ∀ i j, j ≠ i → ∀ t, r i (inr t) < r i (inl j)

variable [Nonempty T]

omit [DecidableEq I] [Fintype I] [Fintype T] [DecidableEq T] in
lemma base_first (h : Orders r) (U : Finset (I ⊕ T)) (i : I) :
    first r U i (inl i) := by
  intro x _
  cases x with
  | inl j =>
    by_cases hj : j = i
    · exact hj ▸ le_rfl
    obtain ⟨t⟩ := ‹Nonempty T›
    exact (h.low i t).le.trans (h.high i j hj t).le
  | inr t => exact (h.low i t).le

def boundary (T : Type) [DecidableEq T] (c : I) : Finset (I ⊕ T) := (univ.erase c).image inl

omit [Fintype T] [Nonempty T] in
@[simp] lemma mem_boundary {c j : I} : (inl j : I ⊕ T) ∈ boundary T c ↔ j ≠ c := by
  simp [boundary]

omit [Fintype T] [Nonempty T] in
@[simp] lemma notMem_boundary {c : I} (t : T) : (inr t : I ⊕ T) ∉ boundary T c := by
  simp [boundary]

omit [Fintype T] in
lemma boundary_ridge (h : Orders r) (col : T → I) (c : I) :
    ridge (face r) (Sum.elim id col) c (boundary T c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    cases y with
    | inl i => exact ⟨i, base_first r h _ i⟩
    | inr t =>
      refine ⟨c, fun x hx => ?_⟩
      cases x with
      | inl j => exact (h.high c j (mem_boundary.mp hx) t).le
      | inr u => exact (notMem_boundary u hx).elim
  · rw [boundary, card_image_of_injective _ inl_injective, card_erase_of_mem (mem_univ c),
      card_univ]
    have := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨c⟩)
    omega
  · rw [boundary, ← image_comp]
    exact image_id

lemma boundary_extension (h : Orders r) (c : I) :
    (extensions (face r) (boundary T c)).card = 1 := by
  obtain ⟨p, _, hp⟩ := exists_max_image univ (fun t : T => r c (inr t)) univ_nonempty
  have he (y) (hy : y ∈ extensions (face r) (boundary T c)) : y = inr p := by
    obtain ⟨hn, hu⟩ := mem_extensions.mp hy
    obtain ⟨i, hi⟩ := hu (inr p)
    have hii : i = c := by
      by_contra hne
      exact (h.low i p).not_ge (hi _ (mem_insert_of_mem (mem_boundary.mpr hne)))
    subst i
    have hh := hi _ (mem_insert_self _ _)
    cases y with
    | inl j =>
      have : j = c := by simpa using hn
      subst j
      exact ((h.low c p).not_ge hh).elim
    | inr t => exact h.inj c (le_antisymm (hp t (mem_univ _)) hh)
  refine card_eq_one.mpr ⟨inr p, ?_⟩
  ext y
  rw [mem_singleton]
  refine ⟨he y, ?_⟩
  rintro rfl
  refine mem_extensions.mpr ⟨notMem_boundary _, fun x => ?_⟩
  cases x with
  | inl j => exact ⟨j, base_first r h _ j⟩
  | inr t =>
    refine ⟨c, (first_insert r).mpr ⟨hp t (mem_univ _), ?_⟩⟩
    intro v hv
    cases v with
    | inl j => exact (h.high _ _ (mem_boundary.mp hv) _).le
    | inr u => exact (notMem_boundary u hv).elim

omit [Fintype T] [Nonempty T] in
lemma has_point {col : T → I} {c : I} {U : Finset (I ⊕ T)}
    (he : U.image (Sum.elim id col) = univ.erase c)
    (hu : U ≠ boundary T c) : ∃ t, inr t ∈ U := by
  by_contra! h
  apply hu
  ext x
  cases x with
  | inl i =>
    rw [mem_boundary]
    constructor
    · intro hi
      have hh : i ∈ U.image (Sum.elim id col) := mem_image_of_mem _ hi
      rw [he] at hh
      exact (mem_erase.mp hh).1
    · intro hi
      have hh : i ∈ U.image (Sum.elim id col) := he.symm ▸ mem_erase.mpr ⟨hi, mem_univ _⟩
      obtain ⟨j, hj, hj'⟩ := mem_image.mp hh
      cases j with
      | inl k =>
        change k = i at hj'
        exact hj' ▸ hj
      | inr t => exact (h t hj).elim
  | inr t => simp [h]

/-- **Scarf's lemma**, used in the proof of Brouwer's theorem. -/
theorem ordinal [Nonempty I] (h : Orders r) (col : T → I) :
    ∃ U, face r U ∧ U.card = Fintype.card I ∧ U.image (Sum.elim id col) = univ := by
  obtain ⟨c⟩ := ‹Nonempty I›
  refine parity _ _ c (mono r) _ (boundary_ridge r h col c) (boundary_extension r h c) ?_
  rintro U ⟨hu, hc, he⟩ hn
  obtain ⟨t, ht⟩ := has_point he hn
  refine two_extensions r h.inj hu ⟨_, ht⟩ hc fun i => ⟨inl i, base_first r h U i, ?_⟩
  intro j hj
  by_contra hne
  exact (h.high j i (Ne.symm hne) t).not_ge (hj _ ht)

end RuskeySavage.Scarf
