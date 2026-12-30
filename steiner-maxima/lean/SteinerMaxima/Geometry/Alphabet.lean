module

public import SteinerMaxima.Geometry.Skeleton

@[expose] public section

/-! Identifying each model with all the allowed coordinate vectors. -/

namespace SteinerMaxima.Geometry

open Finset SteinerMatchings
open scoped BigOperators Classical

noncomputable section

variable {d n p r : ℕ} {o : Bool} {E F : System n}
  {x y : Fin n → Fin r → ZMod p}

def alphabet (p r : ℕ) [NeZero p] (o : Bool) : Finset (Fin r → ZMod p) :=
  univ.filter fun t => o = false ∨ t ≠ 0

theorem mem_alphabet [NeZero p] {t : Fin r → ZMod p} :
    t ∈ alphabet p r o ↔ o = false ∨ t ≠ 0 := by simp [alphabet]

theorem alphabet_card [NeZero p] (hf : Family d p r n o) :
    (alphabet p r o).card = n := by
  rcases hf with ⟨_,rfl,h,rfl⟩|⟨_,rfl,h,_,rfl⟩|⟨_,rfl,h,rfl⟩
  · simp [alphabet,Fintype.card_fun,ZMod.card,h]
  · have hh : alphabet 2 r true = univ.erase 0 := by ext; simp [alphabet]
    rw [hh,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fun,ZMod.card,
      Fintype.card_fin,← h]
    omega
  · simp [alphabet,Fintype.card_fun,ZMod.card,h]

theorem nonzero_prime (hf : Family d p r n o) : NeZero p := by
  rcases hf with ⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> infer_instance

theorem existence : Existence := by
  intro b m q k u hf
  have hp := nonzero_prime hf
  let e : Fin m ≃ ↥(alphabet q k u) := Fintype.equivOfCardEq (by simp [alphabet_card hf])
  let a := fun i => (e i).val
  refine ⟨blocks b a,⟨a,⟨Subtype.val_injective.comp e.injective,?_⟩,rfl⟩⟩
  intro y
  rw [← mem_alphabet]
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro hy
    obtain ⟨i,h⟩ := e.surjective ⟨y,hy⟩
    exact ⟨i,congrArg Subtype.val h⟩

theorem block_iff {B : Finset (Fin n)} :
    B ∈ blocks d x ↔ B.card = d ∧ ∑ i ∈ B, x i = 0 := by
  simp [blocks]

theorem alphabet_equiv (hx : Coordinates o x) (hy : Coordinates o y) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, y (e i) = x i := by
  choose e he using fun i => (hy.2 (x i)).mpr ((hx.2 _).mp ⟨i,rfl⟩)
  have hi : Function.Injective e := by
    intro i j h
    apply hx.1
    rw [← he i,← he j,h]
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hi),he⟩

end

end SteinerMaxima.Geometry
